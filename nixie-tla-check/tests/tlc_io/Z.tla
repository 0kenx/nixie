---- MODULE Z ----
EXTENDS Naturals, Sequences, Lib
CONSTANTS n1, n2, N
VARIABLES pc, msgs, zeta, alpha, count, owner, queue, kk
v == <<pc, msgs, zeta, alpha, count, owner, queue, kk>>
Init == /\ pc = [p \in {n2, n1} |-> "idle"] /\ msgs = {} /\ zeta = [zed |-> 1, abc |-> "x"] /\ alpha = {"b", "a", "zed", "lib"}
        /\ count = 0 /\ owner \in {n1, n2} /\ queue = <<>> /\ kk = {TRUE, FALSE}
Send(p) == /\ pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "wait"] /\ msgs' = msgs \cup {[to |-> p, from |-> owner]}
           /\ UNCHANGED <<zeta, alpha, count, owner, queue, kk>>
Recv == LET G == count < N IN \/ G /\ \E m \in msgs : /\ queue' = Append(queue, m) /\ msgs' = msgs \ {m} /\ count' = count + 1 /\ UNCHANGED <<pc, zeta, alpha, owner, kk>>
                              \/ G /\ count = 7 /\ UNCHANGED v
Rest(p, q) == p # q /\ pc[p] = "wait" /\ pc[q] = "wait" /\ LibA(pc) /\ UNCHANGED v
Next == (\E p \in {n1, n2} : Send(p) \/ Recv) \/ \E p, q \in {n1, n2} : Rest(p, q)
Spec == Init /\ [][Next]_v
TypeOK == count \in 0..N
Two == Len(queue) < 2
Mono == [][count' >= count]_v
Down == [][count' = count]_v
Live == <>(count = 2)
Pos == [](count < 1)
Con == count < 1
====
