//! JSON-based model persistence.
//!
//! Models are saved with a version-tagged envelope so that future changes to
//! the serialisation schema can be detected at load time.

use super::knn::KnnRegressor;
use super::linear::LinearRegressor;
use super::models::DifficultyModel;
use super::tree::RegressionTree;

/// Version string embedded in every saved model file.
const CURRENT_VERSION: &str = "0.2.2";

/// Top-level envelope wrapping any serialised model.
#[derive(serde::Serialize, serde::Deserialize)]
struct Envelope {
    /// Crate version at save time.
    nixie_predictor_version: String,
    /// Model kind discriminator ("linear", "knn", "tree").
    kind: String,
    /// The serialised model as a JSON value.
    payload: serde_json::Value,
}

/// Persist `model` to a JSON file at `path`.
///
/// The file is written atomically in the sense that the entire content is
/// produced before `write` is called; on error the file may be partially
/// written.
///
/// # Errors
///
/// Returns an [`std::io::Error`] if serialisation or the file write fails.
pub fn save_to_file(model: &dyn DifficultyModel, path: &std::path::Path) -> std::io::Result<()> {
    let model_json = model.to_json();
    let payload: serde_json::Value = serde_json::from_str(&model_json)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    let envelope = Envelope {
        nixie_predictor_version: CURRENT_VERSION.to_string(),
        kind: model.name().to_string(),
        payload,
    };

    let json = serde_json::to_string_pretty(&envelope)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    std::fs::write(path, json)
}

/// Load a model from the JSON file at `path`.
///
/// The `kind` field in the envelope determines which concrete type is
/// deserialised.
///
/// # Errors
///
/// Returns an [`std::io::Error`] if:
/// * the file cannot be read,
/// * the JSON is malformed,
/// * the version does not match `CURRENT_VERSION`, or
/// * the `kind` is not one of "linear", "knn", "tree".
pub fn load_from_file(path: &std::path::Path) -> std::io::Result<Box<dyn DifficultyModel>> {
    let bytes = std::fs::read(path)?;

    let envelope: Envelope = serde_json::from_slice(&bytes)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    if envelope.nixie_predictor_version != CURRENT_VERSION {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!(
                "version mismatch: expected {CURRENT_VERSION}, got {}",
                envelope.nixie_predictor_version
            ),
        ));
    }

    let payload_str = serde_json::to_string(&envelope.payload)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    match envelope.kind.as_str() {
        "linear" => {
            let model = LinearRegressor::from_json(&payload_str)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
            Ok(Box::new(model))
        }
        "knn" => {
            let model = KnnRegressor::from_json(&payload_str)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
            Ok(Box::new(model))
        }
        "tree" => {
            let model = RegressionTree::from_json(&payload_str)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
            Ok(Box::new(model))
        }
        other => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("unknown predictor kind: {other}"),
        )),
    }
}

#[cfg(test)]
mod tests;
