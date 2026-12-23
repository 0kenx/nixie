---- MODULE Base ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Up == x < N /\ x' = x + 1
Next == Up \/ (x = N /\ x' = 0)
Spec == Init /\ [][Next]_x
Fair == Spec /\ WF_x(Next)
Small == x <= N
Low == x < 2
Top == []<>(x = N)
====
