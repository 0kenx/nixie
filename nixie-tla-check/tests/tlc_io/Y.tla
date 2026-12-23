---- MODULE Y ----
EXTENDS Naturals
VARIABLES x
Init == x \in 0..9
Next == x < 12 /\ x' = x + 1
Spec == Init /\ [][x < 12 /\ x' = x + 1]_x
Spec2 == Init /\ [][Next]_x
Ok == x # 11
====
