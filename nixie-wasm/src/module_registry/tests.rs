//! `tests`: tests for `module_registry`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_version_parsing() {
    let v = Version::parse("1.2.3").expect("test operation should succeed");
    assert_eq!(v.major, 1);
    assert_eq!(v.minor, 2);
    assert_eq!(v.patch, 3);
}

#[test]
fn test_version_invalid_format() {
    assert!(Version::parse("1.2").is_err());
    assert!(Version::parse("1.2.3.4").is_err());
    assert!(Version::parse("a.b.c").is_err());
}

#[test]
fn test_version_compatibility() {
    let v1 = Version::new(1, 2, 3);
    let v2 = Version::new(1, 3, 0);
    let v3 = Version::new(2, 0, 0);

    assert!(v2.is_compatible_with(&v1));
    assert!(!v1.is_compatible_with(&v2));
    assert!(!v3.is_compatible_with(&v1));
}

#[test]
fn test_version_display() {
    let v = Version::new(1, 2, 3);
    assert_eq!(v.to_string(), "1.2.3");
}

#[test]
fn test_module_info_builder() {
    let info = ModuleInfo::new("test", Version::new(1, 0, 0))
        .with_capability("linear")
        .with_capability("nonlinear")
        .with_size(1024);

    assert_eq!(info.name, "test");
    assert_eq!(info.capabilities.len(), 2);
    assert_eq!(info.size_bytes, 1024);
}

#[test]
fn test_registry_registration() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("arithmetic", Version::new(1, 0, 0));

    assert!(registry.register_module(info).is_ok());
    assert!(registry.is_registered("arithmetic_v1.0.0"));
}

#[test]
fn test_registry_duplicate_registration() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("arithmetic", Version::new(1, 0, 0));

    assert!(registry.register_module(info.clone()).is_ok());
    assert!(registry.register_module(info).is_err());
}

#[test]
fn test_capability_index() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("arithmetic", Version::new(1, 0, 0))
        .with_capability("linear")
        .with_capability("integer");

    registry
        .register_module(info)
        .expect("test operation should succeed");

    assert!(registry.has_capability("linear"));
    assert!(registry.has_capability("integer"));
    assert!(!registry.has_capability("nonlinear"));
}

#[test]
fn test_module_activation() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("test", Version::new(1, 0, 0));
    let id = info.id.clone();

    registry
        .register_module(info)
        .expect("test operation should succeed");
    assert!(!registry.is_active(&id));

    registry
        .activate_module(&id)
        .expect("test operation should succeed");
    assert!(registry.is_active(&id));

    registry
        .deactivate_module(&id)
        .expect("test operation should succeed");
    assert!(!registry.is_active(&id));
}

#[test]
fn test_cannot_unregister_active_module() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("test", Version::new(1, 0, 0));
    let id = info.id.clone();

    registry
        .register_module(info)
        .expect("test operation should succeed");
    registry
        .activate_module(&id)
        .expect("test operation should succeed");

    assert!(registry.unregister_module(&id).is_err());
}

#[test]
fn test_version_lookup() {
    let mut registry = ModuleRegistry::new();

    let v1 = ModuleInfo::new("test", Version::new(1, 0, 0));
    let v2 = ModuleInfo::new("test", Version::new(2, 0, 0));

    registry
        .register_module(v1)
        .expect("test operation should succeed");
    registry
        .register_module(v2)
        .expect("test operation should succeed");

    let versions = registry.get_all_versions("test");
    assert_eq!(versions.len(), 2);

    let latest = registry
        .get_latest_module("test")
        .expect("test operation should succeed");
    assert_eq!(latest.version, Version::new(2, 0, 0));
}

#[test]
fn test_registry_stats() {
    let mut registry = ModuleRegistry::new();

    let info1 = ModuleInfo::new("arith", Version::new(1, 0, 0)).with_size(1024);
    let info2 = ModuleInfo::new("logic", Version::new(1, 0, 0)).with_size(2048);

    registry
        .register_module(info1)
        .expect("test operation should succeed");
    registry
        .register_module(info2)
        .expect("test operation should succeed");

    let stats = registry.stats();
    assert_eq!(stats.total_modules, 2);
    assert_eq!(stats.total_size_bytes, 3072);
}

#[test]
fn test_unregister_and_clear_report_the_offending_module() {
    let mut registry = ModuleRegistry::new();
    let info = ModuleInfo::new("test", Version::new(1, 0, 0)).with_size(512);
    let id = info.id.clone();

    assert!(matches!(
        registry.unregister_module(&id),
        Err(RegistryError::NotFound(ref missing)) if *missing == id
    ));

    registry
        .register_module(info)
        .expect("test operation should succeed");
    registry
        .activate_module(&id)
        .expect("test operation should succeed");
    assert!(matches!(
        registry.unregister_module(&id),
        Err(RegistryError::ModuleActive(ref active)) if *active == id
    ));
    assert!(matches!(
        registry.clear(),
        Err(RegistryError::ModuleActive(ref active)) if *active == id
    ));
    assert!(registry.is_registered(&id));

    registry
        .deactivate_module(&id)
        .expect("test operation should succeed");
    assert!(registry.unregister_module(&id).is_ok());
    assert!(!registry.is_registered(&id));
    assert_eq!(registry.total_size(), 0);
    assert!(registry.clear().is_ok());
}
