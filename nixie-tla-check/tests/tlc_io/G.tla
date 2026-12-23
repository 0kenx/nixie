---- MODULE G ----
EXTENDS Naturals
VARIABLE x
Init == x = 1 \/ x \in 1..3 \/ x = 2
A == x < 5 /\ x' = x + 1
B == x = 5 /\ x' = 1
Next == A \/ B
S0 == Init /\ [][Next]_x
S1 == S0 /\ WF_x(Next)
S2 == S0 /\ SF_x(A) /\ WF_x(B)
S3 == S0 /\ SF_x(A) /\ SF_x(B)
Bad == x < 4
P1 == <>(x = 5)
P2 == x = 5 ~> x = 1
P3 == []<>(x = 3)
P4 == P1 /\ P2
P5 == <>[](x = 3)
P6 == []<>(x=3) \/ <>[](x = 1)
====
