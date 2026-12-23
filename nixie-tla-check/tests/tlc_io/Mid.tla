---- MODULE Mid ----
EXTENDS Naturals
VARIABLE y
Lim == 3
INSTANCE Base WITH x <- y, N <- Lim
MSpec == Init /\ [][Next]_y
MFair == MSpec /\ WF_y(Next)
MNext == Next
NSpec == Init /\ [][MNext]_y
====
