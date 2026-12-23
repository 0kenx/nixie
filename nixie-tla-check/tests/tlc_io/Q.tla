---- MODULE Q ----
EXTENDS Naturals
VARIABLES x
ASSUME 1 = 2
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
====
