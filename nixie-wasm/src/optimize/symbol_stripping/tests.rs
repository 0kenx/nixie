//! `tests`: tests for `symbol_stripping`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_strip_config() {
    let aggressive = StripConfig::aggressive();
    assert!(aggressive.strip_debug);
    assert!(aggressive.strip_names);
    assert!(aggressive.strip_custom);

    let conservative = StripConfig::conservative();
    assert!(conservative.strip_debug);
    assert!(!conservative.strip_names);
}

#[test]
fn test_symbol_info() {
    let symbol = SymbolInfo {
        name: "test_func".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 100,
        exported: true,
    };

    assert_eq!(symbol.name, "test_func");
    assert_eq!(symbol.symbol_type, SymbolType::Function);
    assert!(symbol.exported);
}

#[test]
fn test_symbol_stripper() {
    let mut stripper = SymbolStripper::new();

    stripper.register_symbol(SymbolInfo {
        name: "exported_func".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 100,
        exported: true,
    });

    stripper.register_symbol(SymbolInfo {
        name: "internal_func".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 50,
        exported: false,
    });

    let config = StripConfig::aggressive();
    let result = stripper.strip(&config);

    // Only internal function should be stripped
    assert_eq!(result.symbols_stripped, 1);
    assert_eq!(result.bytes_saved, 50);
}

#[test]
fn test_keep_patterns() {
    let mut stripper = SymbolStripper::new();

    stripper.register_symbol(SymbolInfo {
        name: "nixie_internal_func".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 50,
        exported: false,
    });

    let config = StripConfig::aggressive().keep_name("nixie_");
    let result = stripper.strip(&config);

    // Should be kept due to pattern
    assert_eq!(result.symbols_stripped, 0);
}

#[test]
fn test_symbol_stats() {
    let mut stripper = SymbolStripper::new();

    stripper.register_symbol(SymbolInfo {
        name: "func1".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 100,
        exported: true,
    });

    stripper.register_symbol(SymbolInfo {
        name: "func2".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 50,
        exported: false,
    });

    let stats = stripper.stats();
    assert_eq!(stats.total_symbols, 2);
    assert_eq!(stats.exported_symbols, 1);
    assert_eq!(stats.functions, 2);
    assert_eq!(stats.total_size_bytes, 150);
}

#[test]
fn test_find_by_type() {
    let mut stripper = SymbolStripper::new();

    stripper.register_symbol(SymbolInfo {
        name: "func1".to_string(),
        symbol_type: SymbolType::Function,
        size_bytes: 100,
        exported: false,
    });

    stripper.register_symbol(SymbolInfo {
        name: "global1".to_string(),
        symbol_type: SymbolType::Global,
        size_bytes: 4,
        exported: false,
    });

    let functions = stripper.find_by_type(SymbolType::Function);
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0].name, "func1");
}

#[test]
fn test_dwarf_sections() {
    assert_eq!(DwarfSection::Info.name(), ".debug_info");
    assert_eq!(DwarfSection::Line.name(), ".debug_line");

    let all_sections = DwarfSection::all();
    assert_eq!(all_sections.len(), 6);
}
