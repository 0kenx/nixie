---- MODULE X ----
EXTENDS Naturals, Sequences
VARIABLES x, big, rec, tup
vars == <<x, big, rec, tup>>
Init == x = 0 /\ big = 1..30 /\ rec = [alpha |-> 1] /\ tup = <<>>
Step == /\ x = 0 /\ x' = 1 /\ big' = [i \in 1..40 |-> i * 1000]
        /\ rec' = [alphabet |-> "a long string value", betabet |-> {"another", "set", "of", "strings"}, gam |-> <<1, 2>>]
        /\ tup' = <<{"aaaaaaaaaaaaaaaaaaaaaa", "bbbbbbbbbbbbbbbbbbbbbbbbbbbb"}, [k |-> "ccccccccccccccccccccccccccc", l |-> 5]>>
Step2 == /\ x = 1 /\ x' = 2 /\ big' = [i \in 5..25 |-> {i, i+1}]
         /\ rec' = [a |-> [b |-> [c |-> 1..30, d |-> "ddddddddddddddddddddddddd"], e |-> "eeeeeeeeeeeeeeeeeeeeeeee"]] /\ tup' = <<tup, tup>>
Next == Step \/ Step2 \/ \E n \in {2, 3} : x = n /\ x' = 9 /\ UNCHANGED <<big, rec, tup>>
Spec == Init /\ [][Next]_vars
Ok == x # 9
====
