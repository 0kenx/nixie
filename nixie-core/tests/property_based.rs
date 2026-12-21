//! Property-based testing entry point for nixie-core
//!
//! Run with: just t nixie-core 'test(/property_based::/)'

#![cfg(feature = "property-tests")]

mod property_tests;
