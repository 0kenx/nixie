//! `tests`: tests for `propagation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_priority_ordering() {
    let mut queue = PropagationQueue::new();

    // Enqueue in reverse priority order
    queue.enqueue(Propagation::low(TermId::new(1), None, TheoryId::LIA));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::EUF));
    queue.enqueue(Propagation::critical(TermId::new(3), None, TheoryId::EUF));

    // Should dequeue in priority order (critical first)
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .literal,
        TermId::new(3)
    );
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .literal,
        TermId::new(2)
    );
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .literal,
        TermId::new(1)
    );
}

#[test]
fn test_deduplication() {
    let mut queue = PropagationQueue::new();

    let prop1 = Propagation::normal(TermId::new(1), None, TheoryId::EUF);
    let prop2 = Propagation::normal(TermId::new(1), None, TheoryId::LRA);

    assert!(queue.enqueue(prop1));
    assert!(!queue.enqueue(prop2)); // Should be deduplicated

    assert_eq!(queue.len(), 1);
    assert_eq!(queue.stats().deduplicated, 1);
}

#[test]
fn test_without_dedup() {
    let mut queue = PropagationQueue::without_dedup();

    let prop1 = Propagation::normal(TermId::new(1), None, TheoryId::EUF);
    let prop2 = Propagation::normal(TermId::new(1), None, TheoryId::LRA);

    assert!(queue.enqueue(prop1));
    assert!(queue.enqueue(prop2)); // Should NOT be deduplicated

    assert_eq!(queue.len(), 2);
    assert_eq!(queue.stats().deduplicated, 0);
}

#[test]
fn test_empty_queue() {
    let mut queue = PropagationQueue::new();
    assert!(queue.is_empty());
    assert_eq!(queue.len(), 0);
    assert!(queue.dequeue().is_none());
}

#[test]
fn test_peek() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::EUF));

    // Peek shouldn't remove the item
    assert_eq!(
        queue.peek().expect("test operation should succeed").literal,
        TermId::new(1)
    );
    assert_eq!(queue.len(), 1);

    // Dequeue should remove it
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .literal,
        TermId::new(1)
    );
    assert_eq!(queue.len(), 0);
}

#[test]
fn test_clear() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));

    assert_eq!(queue.len(), 2);

    queue.clear();
    assert_eq!(queue.len(), 0);
    assert!(queue.is_empty());
}

#[test]
fn test_batch_enqueue() {
    let mut queue = PropagationQueue::new();

    let props = vec![
        Propagation::normal(TermId::new(1), None, TheoryId::EUF),
        Propagation::normal(TermId::new(2), None, TheoryId::LRA),
        Propagation::high(TermId::new(3), None, TheoryId::EUF),
    ];

    queue.enqueue_batch(props);
    assert_eq!(queue.len(), 3);

    // High priority should come first
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .literal,
        TermId::new(3)
    );
}

#[test]
fn test_retain() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));
    queue.enqueue(Propagation::normal(TermId::new(3), None, TheoryId::EUF));

    // Keep only EUF propagations
    queue.retain(|p| p.theory == TheoryId::EUF);

    assert_eq!(queue.len(), 2);
}

#[test]
fn test_drain_theory() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));
    queue.enqueue(Propagation::normal(TermId::new(3), None, TheoryId::EUF));

    let euf_props = queue.drain_theory(TheoryId::EUF);

    assert_eq!(euf_props.len(), 2);
    assert_eq!(queue.len(), 1);
    assert_eq!(
        queue
            .dequeue()
            .expect("test operation should succeed")
            .theory,
        TheoryId::LRA
    );
}

#[test]
fn test_statistics() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::critical(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::EUF)); // Duplicate

    let stats = queue.stats();
    assert_eq!(stats.total_enqueued, 3);
    assert_eq!(stats.deduplicated, 1);
    assert_eq!(stats.by_priority[PropagationPriority::Critical as usize], 1);
    assert_eq!(stats.by_priority[PropagationPriority::Normal as usize], 2);
}

#[test]
fn test_dedup_rate() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(1), None, TheoryId::LRA));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));

    // 2 duplicates out of 4 total = 50%
    assert!((queue.stats().dedup_rate() - 0.5).abs() < 0.001);
}

#[test]
fn test_len_at_priority() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::critical(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::critical(TermId::new(2), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(3), None, TheoryId::LRA));

    assert_eq!(queue.len_at_priority(PropagationPriority::Critical), 2);
    assert_eq!(queue.len_at_priority(PropagationPriority::Normal), 1);
    assert_eq!(queue.len_at_priority(PropagationPriority::Low), 0);
}

#[test]
fn test_propagation_constructors() {
    let lit = TermId::new(1);
    let reason = Some(TermId::new(2));
    let theory = TheoryId::EUF;

    let critical = Propagation::critical(lit, reason, theory);
    assert_eq!(critical.priority, PropagationPriority::Critical);

    let high = Propagation::high(lit, reason, theory);
    assert_eq!(high.priority, PropagationPriority::High);

    let normal = Propagation::normal(lit, reason, theory);
    assert_eq!(normal.priority, PropagationPriority::Normal);

    let low = Propagation::low(lit, reason, theory);
    assert_eq!(low.priority, PropagationPriority::Low);
}

#[test]
fn test_iter() {
    let mut queue = PropagationQueue::new();

    queue.enqueue(Propagation::critical(TermId::new(1), None, TheoryId::EUF));
    queue.enqueue(Propagation::normal(TermId::new(2), None, TheoryId::LRA));

    let count = queue.iter().count();
    assert_eq!(count, 2);
}
