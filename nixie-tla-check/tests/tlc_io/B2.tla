---- MODULE B2 ----
EXTENDS Integers, TLC
VARIABLES a, b
Init == /\ \/ a = 1..1
           \/ a = {1}
           \/ a = 3..2
           \/ a = {}
        /\ b \in {0, 0 - 1}
Next == /\ b < 1 /\ b' = b + 1
        /\ a' = IF b = 0 THEN a \cup (2..4) ELSE [q |-> 5..7, r |-> {x \in 1..3 : TRUE}, s |-> a \cap a, t |-> SUBSET {}, u |-> (1 :> 2), v |-> (1 :> 2 @@ 2 :> 5), w |-> [1..2 -> {3}], z |-> {1..2, {1,2}}]
Ok == b < 1
Ok0 == b = 0
E == b < 5 /\ a
====
