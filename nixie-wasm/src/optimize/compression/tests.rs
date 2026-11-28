//! `tests`: tests for `compression`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_compression_formats() {
    assert_eq!(CompressionFormat::Gzip.name(), "gzip");
    assert_eq!(CompressionFormat::Brotli.extension(), ".br");
    assert_eq!(CompressionFormat::Gzip.content_encoding(), Some("gzip"));
}

#[test]
fn test_compression_levels() {
    assert_eq!(CompressionLevel::Fastest.gzip_level(), 1);
    assert_eq!(CompressionLevel::Best.gzip_level(), 9);
    assert_eq!(CompressionLevel::Best.brotli_level(), 11);
}

#[test]
fn test_compressor_gzip() {
    let compressor = Compressor::new();
    let data = b"Hello, World! ".repeat(100);

    let compressed = compressor
        .compress(&data, CompressionFormat::Gzip, CompressionLevel::Default)
        .expect("test operation should succeed");

    assert!(compressed.len() < data.len());

    let decompressed = compressor
        .decompress(&compressed, CompressionFormat::Gzip)
        .expect("test operation should succeed");

    assert_eq!(data.to_vec(), decompressed);
}

#[test]
fn test_compressor_brotli() {
    let compressor = Compressor::new();
    let data = b"Test data for brotli compression. ".repeat(50);

    let compressed = compressor
        .compress(&data, CompressionFormat::Brotli, CompressionLevel::Default)
        .expect("test operation should succeed");

    assert!(compressed.len() < data.len());

    let decompressed = compressor
        .decompress(&compressed, CompressionFormat::Brotli)
        .expect("test operation should succeed");

    assert_eq!(data.to_vec(), decompressed);
}

#[test]
fn test_compression_result() {
    let result = CompressionResult {
        original_size: 1000,
        compressed_size: 600,
        ratio: 0.6,
        time_ms: 10.0,
        format: CompressionFormat::Gzip,
        level: CompressionLevel::Default,
    };

    assert_eq!(result.bytes_saved(), 400);
    assert_eq!(result.reduction_percent(), 40.0);
}

#[test]
fn test_empty_data() {
    let compressor = Compressor::new();
    let result = compressor.compress(&[], CompressionFormat::Gzip, CompressionLevel::Default);

    assert!(result.is_err());
}

#[test]
fn test_compression_stats() {
    let mut stats = CompressionStats::new();

    let result1 = CompressionResult {
        original_size: 1000,
        compressed_size: 600,
        ratio: 0.6,
        time_ms: 10.0,
        format: CompressionFormat::Gzip,
        level: CompressionLevel::Default,
    };

    let result2 = CompressionResult {
        original_size: 2000,
        compressed_size: 1200,
        ratio: 0.6,
        time_ms: 20.0,
        format: CompressionFormat::Brotli,
        level: CompressionLevel::Best,
    };

    stats.add_result(&result1);
    stats.add_result(&result2);

    assert_eq!(stats.compressions, 2);
    assert_eq!(stats.total_bytes_in, 3000);
    assert_eq!(stats.total_bytes_out, 1800);
    assert_eq!(stats.avg_ratio(), 0.6);
    assert_eq!(stats.avg_time_ms(), 15.0);
}
