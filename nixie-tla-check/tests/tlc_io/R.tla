---- MODULE R ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
A == x < 3 /\ x' = x + 1
B == x = 3 /\ x' = 1
Next == A \/ B
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Zero == []<>(x = 0)
Safe == [](x < 2)
Fin == x' = x \/ x < 3
C == x < 2
TypeErr == x + "a" = 1
====
