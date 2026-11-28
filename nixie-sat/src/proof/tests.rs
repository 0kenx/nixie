//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::sync::{Arc, Mutex};

/// A tracer that records every event it receives into a shared buffer.
struct RecordingTracer {
    events: Arc<Mutex<Vec<String>>>,
}
impl Tracer for RecordingTracer {
    fn add_original_clause(&mut self, id: i64, _r: bool, _c: &[i32], _rest: bool) {
        self.events.lock().unwrap().push(format!("orig:{id}"));
    }
    fn add_derived_clause(&mut self, id: i64, _r: bool, _w: i32, c: &[i32], _ch: &[i64]) {
        self.events
            .lock()
            .unwrap()
            .push(format!("der:{id}:{}", c.len()));
    }
    fn delete_clause(&mut self, id: i64, _r: bool, _c: &[i32]) {
        self.events.lock().unwrap().push(format!("del:{id}"));
    }
    fn report_status(&mut self, status: i32, _id: i64) {
        self.events.lock().unwrap().push(format!("status:{status}"));
    }
}

#[test]
fn fans_out_to_all_tracers() {
    let buf_a = Arc::new(Mutex::new(Vec::<String>::new()));
    let buf_b = Arc::new(Mutex::new(Vec::<String>::new()));
    let mut p = Proof::new();
    p.connect(Box::new(RecordingTracer {
        events: buf_a.clone(),
    }));
    p.connect(Box::new(RecordingTracer {
        events: buf_b.clone(),
    }));
    p.add_derived_clause(5, true, &[1, -2], &[1, 2]);
    p.delete_clause(5, true, &[]);
    p.report_status(20, 5);
    drop(p);
    let mut got: Vec<String> = buf_a.lock().unwrap().clone();
    got.extend(buf_b.lock().unwrap().iter().cloned());
    assert_eq!(
        got,
        vec![
            "der:5:2",
            "del:5",
            "status:20", //
            "der:5:2",
            "del:5",
            "status:20",
        ]
    );
}
