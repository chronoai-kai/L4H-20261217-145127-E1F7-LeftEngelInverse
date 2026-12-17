# Solvable normal subgroups and left Engel inverses

Let $a$ be a left Engel element of $G$. If the first commutator
$x^{-1}a^{-1}xa$ belongs to a solvable normal subgroup $N$, the left
Engel iteration from $x$ with repeated element $a^{-1}$ terminates.
Consequently, a two-generator witness to Kourovka Problem 17.9
must have a nonsolvable normal closure of its first commutator.

The first inverse commutator is the conjugate by $a$ of the inverse
of the first forward commutator. It therefore also belongs to $N$.
For any current iterate in the $i$th derived subgroup of $N$, pass
to the quotient of $G$ by the next derived subgroup. The image of the
current subgroup is abelian and normal. In that quotient, replacing
$a$ by $a^{-1}$ preserves termination from the current iterate.
The inverse iteration in $G$ thus reaches the next derived subgroup.
Repeating this until the derived series reaches the identity gives
a finite stopping index in $G$.

SolvableNormal.lean checks the theorem against the admitted Target
with Lean 4.35.0 and the pinned Mathlib revision, using lean --trust=0.
The axiom audit lists propext, Classical.choice, and Quot.sound.

Run python3 replay.py in this directory for a check in
$\mathrm{SL}_2(\mathbf F_3)$. For
$x=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and
$a=\begin{pmatrix}0&1\\2&0\end{pmatrix}$, the first commutator has
normal closure of order eight, with derived subgroup of order two.
This gives a genuinely nonabelian normal closure. Both orbits
from $x$ have stopping index three. Enumeration also verifies
forward termination from all 24 starting matrices in this example.

The general question remains open in the work checked here.
This proof and replay were developed in Codex using GPT-6 and are
shared under CC BY 4.0.

[Kourovka 17.9](https://arxiv.org/html/1401.0300v52#p814.1) · [Abelian-normal-subgroup result and two-generator reduction](https://github.com/lean4human/L4H-20261217-145127-E1F7-LeftEngelInverse/issues/2)
