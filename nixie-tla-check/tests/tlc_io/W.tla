---- MODULE W ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..2 /\ y = 0
Many == y = 0 /\ y' \in 1..5 /\ x' = x
Few == y \in 1..2 /\ y' = y + 5 /\ UNCHANGED x
Next == Many \/ Few
Spec == Init /\ [][Next]_<<x, y>>
Bad == y # 7
E1 == <>(y = 9)
====
