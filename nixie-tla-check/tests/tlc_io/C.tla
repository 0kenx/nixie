---- MODULE C ----
EXTENDS Naturals
CONSTANTS zz, aa
VARIABLES x
Late == "yy"
Init == x = <<>>
Next == \/ x = <<>> /\ x' = <<CHOOSE s \in {"zeta", "beta"} : TRUE, CHOOSE m \in {zz, aa} : TRUE, CHOOSE s \in {"beta", "yy"} : TRUE>>
        \/ x = <<>> /\ x' = <<CHOOSE r \in {[a |-> 1, b |-> 2], [a |-> 2, b |-> 1]} : TRUE, CHOOSE q \in {[b |-> 1, a |-> 2], [b |-> 2, a |-> 1]} : TRUE>>
        \/ x = <<>> /\ x' = <<[zeta |-> 1, beta |-> 2], [i \in {"zeta", "beta"} |-> i]>>
Spec == Init /\ [][Next]_x
====
