---- MODULE P ----
EXTENDS Naturals, Sequences
CONSTANTS Ps, o
VARIABLES x, rec
vars == <<x, rec>>
Init == x = 0 /\ rec = [p \in Ps |-> "idle"]
Up(d) == /\ x < 4
         /\ x' = x + d
         /\ rec' = [rec EXCEPT ![CHOOSE p \in Ps : TRUE] = "up"]
Wrap == x = 4 /\ x' = 0 /\ UNCHANGED rec
Next == \/ \E d \in {1, 2} : Up(d)
        \/ Wrap
        \/ (x = 3 /\ x' = 1 /\ rec' = rec)
Spec == Init /\ [][Next]_vars
Fair == Spec /\ WF_vars(Next)
SpecD == Init /\ [][\E d \in {1, 2} : Up(d)]_vars
Inv == x < 3
Bad0 == x = 1
All == x <= 5
Top == []<>(x = 2)
Leads == (x = 1) ~> (x = 0)
Mono == [][x' >= x]_vars
Ev == x < 3 \/ rec[7] = 1
====
