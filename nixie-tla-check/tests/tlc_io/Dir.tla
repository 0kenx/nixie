---- MODULE Dir ----
EXTENDS Naturals
VARIABLE y
Lim == 3
I == INSTANCE Base WITH x <- y, N <- Lim
J == INSTANCE Mid
DSpec == I!Init /\ [][I!Next]_y
DFair == I!Init /\ y < 1 /\ [][I!Next]_y /\ WF_y(I!Next)
DMid == J!Init /\ [][J!Next]_y
DInh == J!Spec
Low == y < 2
Small == y <= 3
Top == []<>(y = 3)
====
