//! LSP server: glues `lsp-server`'s sync stdio loop to inty.

use std::collections::HashMap;
use std::error::Error;

use lsp_server::{Connection, ExtractError, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, DidSaveTextDocument,
    Notification as LspNotification, PublishDiagnostics,
};
use lsp_types::request::{
    Completion, GotoDefinition, HoverRequest, InlayHintRequest, PrepareRenameRequest, Rename,
    Request as LspRequest, SignatureHelpRequest,
};
use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionOptions, CompletionParams, CompletionResponse,
    Diagnostic, GotoDefinitionParams, GotoDefinitionResponse, Hover, HoverContents, HoverParams,
    HoverProviderCapability, InlayHint, InlayHintKind, InlayHintLabel, InlayHintParams, Location,
    MarkupContent, MarkupKind, OneOf, ParameterInformation, ParameterLabel, PrepareRenameResponse,
    PublishDiagnosticsParams, RenameOptions, RenameParams, ServerCapabilities, SignatureHelp,
    SignatureHelpOptions, SignatureHelpParams, SignatureInformation, TextDocumentPositionParams,
    TextDocumentSyncKind, TextEdit, Uri, WorkDoneProgressOptions, WorkspaceEdit,
};
use serde::{de::DeserializeOwned, Serialize};

use crate::analysis::Analysis;
use crate::convert::{
    byte_to_position, error_to_diagnostic, position_to_byte, span_to_range, warning_to_diagnostic,
};

/// One in-memory document.
struct Document {
    text: String,
    analysis: Analysis,
}

/// Owns the connection and document map; its `run` method is the
/// message loop.
pub struct Server {
    connection: Connection,
    documents: HashMap<Uri, Document>,
}

impl Server {
    /// Create a server bound to the given `Connection`. For production
    /// use prefer [`run_stdio`]; this constructor is exposed so tests
    /// can pair the server with `Connection::memory()`.
    pub fn new(connection: Connection) -> Self {
        Server {
            connection,
            documents: HashMap::new(),
        }
    }

    /// Drive the server until the client sends `shutdown` + `exit`.
    pub fn run(mut self) -> Result<(), Box<dyn Error + Sync + Send>> {
        // Initialize handshake.
        let (id, _params_json) = self.connection.initialize_start()?;
        let init_result = serde_json::json!({
            "capabilities": server_capabilities(),
            "serverInfo": {
                "name": "inty-lsp",
                "version": env!("CARGO_PKG_VERSION"),
            },
        });
        self.connection.initialize_finish(id, init_result)?;

        // Main loop.
        for msg in &self.connection.receiver.clone() {
            match msg {
                Message::Request(req) => {
                    if self.connection.handle_shutdown(&req)? {
                        return Ok(());
                    }
                    self.handle_request(req)?;
                }
                Message::Response(_) => {
                    // We don't issue server-to-client requests yet, so
                    // any response is ignored.
                }
                Message::Notification(not) => {
                    self.handle_notification(not)?;
                }
            }
        }
        Ok(())
    }

    fn handle_request(&mut self, req: Request) -> Result<(), Box<dyn Error + Sync + Send>> {
        let id = req.id.clone();
        let method = req.method.clone();

        if let Some(params) = cast_req::<HoverRequest>(&req)? {
            let result = self.on_hover(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<GotoDefinition>(&req)? {
            let result = self.on_definition(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<PrepareRenameRequest>(&req)? {
            let result = self.on_prepare_rename(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<Rename>(&req)? {
            let result = self.on_rename(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<Completion>(&req)? {
            let result = self.on_completion(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<SignatureHelpRequest>(&req)? {
            let result = self.on_signature_help(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }
        if let Some(params) = cast_req::<InlayHintRequest>(&req)? {
            let result = self.on_inlay_hint(params);
            self.respond_ok(id, &result)?;
            return Ok(());
        }

        // Unknown request — answer with MethodNotFound so the client
        // doesn't hang on the id.
        self.connection.sender.send(Message::Response(Response {
            id,
            result: None,
            error: Some(lsp_server::ResponseError {
                code: lsp_server::ErrorCode::MethodNotFound as i32,
                message: format!("Method not found: {}", method),
                data: None,
            }),
        }))?;
        Ok(())
    }

    fn handle_notification(
        &mut self,
        not: Notification,
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        let method = not.method.clone();
        if let Some(params) = cast_not::<DidOpenTextDocument>(&not)? {
            let uri = params.text_document.uri.clone();
            self.update_document(uri, params.text_document.text)?;
            return Ok(());
        }
        if let Some(params) = cast_not::<DidChangeTextDocument>(&not)? {
            let uri = params.text_document.uri.clone();
            // We advertise full sync, so the last change has the whole
            // new text.
            if let Some(change) = params.content_changes.into_iter().last() {
                self.update_document(uri, change.text)?;
            }
            return Ok(());
        }
        if cast_not::<DidSaveTextDocument>(&not)?.is_some() {
            // No-op: we re-check on every change.
            return Ok(());
        }
        if let Some(params) = cast_not::<DidCloseTextDocument>(&not)? {
            self.documents.remove(&params.text_document.uri);
            self.publish_diagnostics(&params.text_document.uri, &[])?;
            return Ok(());
        }
        let _ = method; // unknown notifications are silently ignored
        Ok(())
    }

    fn update_document(
        &mut self,
        uri: Uri,
        text: String,
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        // Run the heavy check on a worker thread with a 64 MB stack.
        // The LSP server lives in whatever stack the editor's
        // launcher hands it (8 MB on Linux, smaller on some
        // editor-embedded transports), which isn't enough headroom
        // for the existing `Type::apply_subst` depth cap to fire
        // before the OS guard page on htmx-class single-file
        // documents. See `crates/inty/src/worker.rs` for the
        // rationale shared with the CLI subcommands.
        // Pick the frontend from the document URI's extension; default to
        // JavaScript for anything unrecognised.
        let lang = inty::frontends::Language::from_path(uri.as_str())
            .unwrap_or(inty::frontends::Language::JavaScript);
        // A saved file's imports resolve relative to it, as the CLI's do.
        let path = file_path(&uri);
        let analysis = {
            let text = text.clone();
            inty::worker::run_with_inference_stack("inty-lsp-infer", move || {
                Analysis::check_document(&text, lang, path.as_deref())
            })
        };
        let mut diagnostics: Vec<Diagnostic> = analysis
            .errors
            .iter()
            .map(|e| error_to_diagnostic(&text, e))
            .collect();
        diagnostics.extend(
            analysis
                .warnings()
                .iter()
                .map(|w| warning_to_diagnostic(&text, w)),
        );
        self.publish_diagnostics(&uri, &diagnostics)?;
        self.documents.insert(uri, Document { text, analysis });
        Ok(())
    }

    fn publish_diagnostics(
        &self,
        uri: &Uri,
        diagnostics: &[Diagnostic],
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        let params = PublishDiagnosticsParams {
            uri: uri.clone(),
            diagnostics: diagnostics.to_vec(),
            version: None,
        };
        let not = Notification {
            method: PublishDiagnostics::METHOD.to_string(),
            params: serde_json::to_value(params)?,
        };
        self.connection.sender.send(Message::Notification(not))?;
        Ok(())
    }

    fn respond_ok<R: Serialize>(
        &self,
        id: RequestId,
        result: &R,
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        let resp = Response {
            id,
            result: Some(serde_json::to_value(result)?),
            error: None,
        };
        self.connection.sender.send(Message::Response(resp))?;
        Ok(())
    }

    // ---------- Per-feature handlers ----------

    fn on_hover(&self, params: HoverParams) -> Option<Hover> {
        let pos = params.text_document_position_params;
        let doc = self.documents.get(&pos.text_document.uri)?;
        let offset = position_to_byte(&doc.text, pos.position)?;
        let hover = doc.analysis.hover_at(offset)?;
        let value = format!("```ts\n{}: {}\n```", hover.name, hover.type_str);
        Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: Some(span_to_range(&doc.text, hover.span)),
        })
    }

    fn on_definition(&self, params: GotoDefinitionParams) -> Option<GotoDefinitionResponse> {
        let pos = params.text_document_position_params;
        let doc = self.documents.get(&pos.text_document.uri)?;
        let offset = position_to_byte(&doc.text, pos.position)?;
        let (def_span, _) = doc.analysis.resolution.binding_at(offset)?;
        Some(GotoDefinitionResponse::Scalar(Location {
            uri: pos.text_document.uri,
            range: span_to_range(&doc.text, def_span),
        }))
    }

    fn on_prepare_rename(
        &self,
        params: TextDocumentPositionParams,
    ) -> Option<PrepareRenameResponse> {
        let doc = self.documents.get(&params.text_document.uri)?;
        let offset = position_to_byte(&doc.text, params.position)?;
        let (_, hit_span) = doc.analysis.resolution.binding_at(offset)?;
        Some(PrepareRenameResponse::Range(span_to_range(
            &doc.text, hit_span,
        )))
    }

    fn on_rename(&self, params: RenameParams) -> Option<WorkspaceEdit> {
        let pos = params.text_document_position;
        let current_uri = pos.text_document.uri.clone();
        let doc = self.documents.get(&current_uri)?;
        let offset = position_to_byte(&doc.text, pos.position)?;
        let new_name = params.new_name;
        if !is_valid_identifier(&new_name) {
            return None;
        }

        let (def_span, _) = doc.analysis.resolution.binding_at(offset)?;
        let def = doc.analysis.resolution.def_at(def_span)?;
        let def_name = def.name.clone();
        // A binding the parser made (a derived class's base instance,
        // named with a character source can't hold) isn't renamed.
        if def_name.contains('\x04') || def_name == inty::types::INSTANCE_LOCAL {
            return None;
        }

        let mut current_edits: Vec<TextEdit> = Vec::new();
        current_edits.push(TextEdit {
            range: span_to_range(&doc.text, def_span),
            new_text: new_name.clone(),
        });
        for &use_span in doc.analysis.resolution.uses_of(def_span) {
            current_edits.push(TextEdit {
                range: span_to_range(&doc.text, use_span),
                new_text: new_name.clone(),
            });
        }

        // A use the parser repeats (a derived class's base, read by its
        // lowered `super(…)` and by its instance) is edited once.
        let mut seen = std::collections::HashSet::new();
        current_edits.retain(|e| {
            seen.insert((
                e.range.start.line,
                e.range.start.character,
                e.range.end.line,
                e.range.end.character,
            ))
        });

        let mut changes: HashMap<Uri, Vec<TextEdit>> = HashMap::new();
        changes.insert(current_uri.clone(), current_edits);

        // Cross-file: any other open document whose `import` resolves
        // to this file and references this exported name gets edits
        // too. We touch only the imported part of the specifier (so
        // an aliased `{ foo as bar }` updates `foo` but leaves `bar`),
        // plus -- when the import isn't aliased -- the local uses,
        // which the other doc's resolver already tracks.
        for (other_uri, other_doc) in &self.documents {
            if other_uri == &current_uri {
                continue;
            }
            for import in other_doc.analysis.imports() {
                let resolved = resolve_module_uri(other_uri, &import.source);
                if resolved.as_ref() != Some(&current_uri) {
                    continue;
                }
                if import.imported != def_name {
                    continue;
                }
                let mut other_edits: Vec<TextEdit> = Vec::new();
                // Rewrite the imported name in the specifier.
                other_edits.push(TextEdit {
                    range: span_to_range(&other_doc.text, import.imported_span),
                    new_text: new_name.clone(),
                });
                // If the import is not aliased the local IS the
                // imported, and the resolver tracks the local-binding
                // span for go-to-def. Update every use.
                if import.local == import.imported {
                    let local_def_span = import.local_span;
                    for &use_span in other_doc.analysis.resolution.uses_of(local_def_span) {
                        other_edits.push(TextEdit {
                            range: span_to_range(&other_doc.text, use_span),
                            new_text: new_name.clone(),
                        });
                    }
                }
                changes
                    .entry(other_uri.clone())
                    .or_default()
                    .extend(other_edits);
            }
        }

        Some(WorkspaceEdit {
            changes: Some(changes),
            document_changes: None,
            change_annotations: None,
        })
    }

    fn on_completion(&self, params: CompletionParams) -> Option<CompletionResponse> {
        let pos = params.text_document_position;
        let doc = self.documents.get(&pos.text_document.uri)?;
        let offset = position_to_byte(&doc.text, pos.position)?;

        // Member completion: cursor immediately after a `.`.
        if let Some(items) = doc
            .analysis
            .member_completions_before_with(&doc.text, offset)
        {
            return Some(CompletionResponse::Array(items));
        }

        // Identifier completion: list everything visible.
        let visible = doc.analysis.resolution.visible_at(offset);
        let items: Vec<CompletionItem> = visible
            .into_iter()
            .map(|def| {
                let kind = match def.kind {
                    crate::resolver::DefKind::Function => CompletionItemKind::FUNCTION,
                    crate::resolver::DefKind::Param => CompletionItemKind::VARIABLE,
                    crate::resolver::DefKind::Const => CompletionItemKind::CONSTANT,
                    crate::resolver::DefKind::Var | crate::resolver::DefKind::Let => {
                        CompletionItemKind::VARIABLE
                    }
                    crate::resolver::DefKind::Catch => CompletionItemKind::VARIABLE,
                    crate::resolver::DefKind::Import => CompletionItemKind::MODULE,
                };
                let detail = doc.analysis.type_of_name(&def.name);
                CompletionItem {
                    label: def.name.clone(),
                    kind: Some(kind),
                    detail,
                    ..Default::default()
                }
            })
            .collect();
        Some(CompletionResponse::Array(items))
    }

    fn on_signature_help(&self, params: SignatureHelpParams) -> Option<SignatureHelp> {
        let pos = params.text_document_position_params;
        let doc = self.documents.get(&pos.text_document.uri)?;
        let offset = position_to_byte(&doc.text, pos.position)?;
        let info = doc.analysis.signature_help_at(&doc.text, offset)?;

        let label = info.signature_label.clone();
        let parameters: Vec<ParameterInformation> = info
            .parameters
            .iter()
            .map(|p: &String| ParameterInformation {
                label: ParameterLabel::Simple(p.clone()),
                documentation: None,
            })
            .collect();
        Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label,
                documentation: None,
                parameters: Some(parameters),
                active_parameter: Some(info.active_parameter),
            }],
            active_signature: Some(0),
            active_parameter: Some(info.active_parameter),
        })
    }

    fn on_inlay_hint(&self, params: InlayHintParams) -> Option<Vec<InlayHint>> {
        let doc = self.documents.get(&params.text_document.uri)?;
        let range = params.range;
        // Editors often request hints with a generous range that may
        // extend past EOF (e.g. last visible line + a buffer). Clamp
        // out-of-range positions to the document bounds rather than
        // returning None.
        let start = position_to_byte(&doc.text, range.start).unwrap_or(0);
        let end = position_to_byte(&doc.text, range.end).unwrap_or(doc.text.len());
        let raw = doc.analysis.inlay_hints_in(start, end);
        Some(
            raw.into_iter()
                .map(|h| InlayHint {
                    position: byte_to_position(&doc.text, h.after_byte),
                    label: InlayHintLabel::String(h.label),
                    kind: Some(InlayHintKind::TYPE),
                    text_edits: None,
                    tooltip: None,
                    padding_left: Some(false),
                    padding_right: Some(false),
                    data: None,
                })
                .collect(),
        )
    }
}

fn server_capabilities() -> ServerCapabilities {
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncKind::FULL.into()),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: WorkDoneProgressOptions::default(),
        })),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".to_string()]),
            ..Default::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".to_string(), ",".to_string()]),
            retrigger_characters: None,
            work_done_progress_options: WorkDoneProgressOptions::default(),
        }),
        inlay_hint_provider: Some(OneOf::Left(true)),
        ..Default::default()
    }
}

fn cast_req<R: LspRequest>(req: &Request) -> Result<Option<R::Params>, ExtractError<Request>>
where
    R::Params: DeserializeOwned,
{
    if req.method == R::METHOD {
        let req = req.clone();
        let (_, params) = req.extract::<R::Params>(R::METHOD)?;
        Ok(Some(params))
    } else {
        Ok(None)
    }
}

fn cast_not<N: LspNotification>(
    not: &Notification,
) -> Result<Option<N::Params>, ExtractError<Notification>>
where
    N::Params: DeserializeOwned,
{
    if not.method == N::METHOD {
        let not = not.clone();
        let params = not.extract::<N::Params>(N::METHOD)?;
        Ok(Some(params))
    } else {
        Ok(None)
    }
}

/// The file a `file://` URI names (percent-escapes decoded); `None` for
/// any other scheme (an unsaved buffer).
fn file_path(uri: &Uri) -> Option<std::path::PathBuf> {
    let encoded = uri.as_str().strip_prefix("file://")?;
    let bytes = encoded.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let escaped = (bytes[i] == b'%')
            .then(|| encoded.get(i + 1..i + 3))
            .flatten()
            .and_then(|hex| u8::from_str_radix(hex, 16).ok());
        match escaped {
            Some(byte) => {
                decoded.push(byte);
                i += 3;
            }
            None => {
                decoded.push(bytes[i]);
                i += 1;
            }
        }
    }
    let path = String::from_utf8(decoded).ok()?;
    Some(std::path::PathBuf::from(path))
}

/// Resolve an import path string (e.g. `"./shared.js"` or
/// `"../lib/foo.js"`) against the importing file's URI to a target
/// URI. Returns `None` for non-`file://` schemes or absolute import
/// paths -- inty's module system is currently relative-only and we
/// don't have access to a wider workspace map here.
fn resolve_module_uri(importer: &Uri, import_path: &str) -> Option<Uri> {
    let imp_str = importer.as_str();
    let prefix = "file://";
    let path_part = imp_str.strip_prefix(prefix)?;
    // Strip optional empty authority `///` -> `/`. fluent_uri keeps it.
    let path_part = path_part
        .strip_prefix('/')
        .map(|s| format!("/{}", s))
        .unwrap_or_else(|| path_part.to_string());
    // Drop the file portion to get the directory.
    let dir_end = path_part.rfind('/')?;
    let dir = &path_part[..dir_end];

    // Combine and normalise. We accept the import path as-is, only
    // resolving `.` and `..` segments. An import that starts with
    // `/` is treated as an absolute path within the same scheme.
    let combined = if import_path.starts_with('/') {
        import_path.to_string()
    } else {
        format!("{}/{}", dir, import_path)
    };
    let normalised = normalise_path(&combined);
    let result = format!("{}{}", prefix, normalised);
    result.parse().ok()
}

fn normalise_path(p: &str) -> String {
    let absolute = p.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for seg in p.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    let body = parts.join("/");
    if absolute {
        format!("/{}", body)
    } else {
        body
    }
}

fn is_valid_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    let first = match chars.next() {
        Some(c) => c,
        None => return false,
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    for c in chars {
        if !(c.is_ascii_alphanumeric() || c == '_' || c == '$') {
            return false;
        }
    }
    !is_reserved_word(s)
}

fn is_reserved_word(s: &str) -> bool {
    matches!(
        s,
        "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "export"
            | "extends"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "import"
            | "in"
            | "instanceof"
            | "new"
            | "null"
            | "return"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "false"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
            | "let"
            | "static"
            | "enum"
            | "await"
            | "implements"
            | "interface"
            | "package"
            | "private"
            | "protected"
            | "public"
    )
}

/// Run the LSP server on stdin/stdout. Returns when the client cleanly
/// shuts down.
pub fn run_stdio() -> Result<(), Box<dyn Error + Sync + Send>> {
    let (connection, threads) = Connection::stdio();
    let server = Server::new(connection);
    server.run()?;
    threads.join()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_path_decodes_a_file_uri() {
        let uri: Uri = "file:///home/me/my%20project/a%2Bb.js".parse().unwrap();
        assert_eq!(
            file_path(&uri),
            Some(std::path::PathBuf::from("/home/me/my project/a+b.js"))
        );
        let untitled: Uri = "untitled:Untitled-1".parse().unwrap();
        assert_eq!(file_path(&untitled), None);
    }
}
