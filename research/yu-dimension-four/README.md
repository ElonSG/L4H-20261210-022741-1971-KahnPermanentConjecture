# Yu's rectangular permanent conjecture in dimension four

Let $F$ be a field, $A$ an invertible $4\times4$ matrix and $B$ a
$4\times3$ matrix of column rank three. There are four distinct column
positions in $[A\mid B]$ for which the resulting square matrix has
nonzero permanent. This proves case $n=4$ of Yang Yu's Conjecture A1.
It also yields the four-dimensional repeated-block case by deleting
any column from the second copy. The frozen Lean4Human target asks
for the repeated-block claim in every dimension.
[Yu, Part Two, §A](https://hal.science/hal-05527398v1) ·
[Anholcer et al., Conjecture 26](https://arxiv.org/pdf/2501.00157v2#page=18) ·
[Frozen target at the base commit](https://github.com/lean4human/L4H-20261210-022741-1971-KahnPermanentConjecture/blob/7ab82a2a737d5d46ccd6ca336a6baa686026ba9e/lean/targets/proposition/Target.lean)

## Written proof

In characteristic two the permanent of $A$ equals its determinant.
Assume $2\ne0$ below. Represent columns by linear forms in
$R=F[x_1,x_2,x_3,x_4]/(x_1^2,x_2^2,x_3^2,x_4^2)$. The coefficient of
$x_1x_2x_3x_4$ in a product of four column forms is their permanent.
For a nonzero cubic in $R$, multiplication followed by taking the top
coefficient gives a nonzero functional on linear forms. A column
from any spanning block therefore completes a nonzero cubic taken
from the other block. See also Kirkup's multilinearity argument.
[Kirkup, §2](https://arxiv.org/pdf/math/0510025v1)

Let $W_A,W_B\subseteq R_2$ be the spans of distinct-column pair
products in each block. The top coefficient of a product is a
perfect pairing on $R_2$, since each squarefree row pair is paired
with its complement. If every four-column permanent vanishes,
$W_A$ and $W_B$ are orthogonal, hence $\dim W_A+\dim W_B\le6$.

Write $M=A^{-1}$ and $M^{[2]}=(M_{ij}^2)$. The span $W_A$ is the
projection onto off-diagonal entries of $ASA^{\mathsf T}$ for
symmetric zero-diagonal matrices $S$. This image before projection
has dimension six, and the diagonal matrices in its kernel are
exactly $\operatorname{diag}(d)$ with
$\operatorname{diag}(M\operatorname{diag}(d)M^{\mathsf T})=M^{[2]}d=0$.
Thus $\dim W_A=2+\operatorname{rank}M^{[2]}$.

If $M^{[2]}$ has rank one, none of its rows or columns vanishes, so
every entry is nonzero. Diagonal row and column scalings of $M$
produce entries $M_{ij}M_{11}/(M_{i1}M_{1j})$. Each has square one by
the rank-one hypothesis. The resulting sign matrix has first row
and column all one. Let $T$ be its integer representative and
$P(X)_{ij}$ the permanent of $X$ with row $i$ and column $j$ removed.
For any such $T$ with nonzero determinant,
$|\det P(\operatorname{adj}T)|$ is $2^{27}$ or $2^{32}$. To check this
calculation, enumerate the $512$ nine-bit strings in row-major
order, using $-1$ at the set bits. Compute the adjugate by signed
order-three determinants, the permanental cofactors by six-term
sums, and their determinant by first-row expansion. The Lean
declaration [`YuFour.signed_cofactor_det`](YuFourSigns.lean) checks
the result by kernel reduction.

The field image of $T$ is invertible, so its integer determinant
is nonzero. The power-of-two determinant remains nonzero in $F$.
Dividing the adjugate by $\det T$ scales its order-three permanents
by $(\det T)^{-3}$. An invertible row or column scaling of a matrix
scales each corresponding cofactor row or column by the product
of the factors on the retained rows or columns. It follows that
$P(A)$ is invertible. For any nonzero column $b$ of $B$, the four
ways to complete triples from $A$ with $b$ give the entries of
$P(A)^{\mathsf T}b$. One is nonzero. This rules out the rank-one
case, leaving $\dim W_A\ge4$ and $\dim W_B\le2$ under the vanishing
assumption.

Use the following consequence of orthogonality. The
complementary-index image of $W_B$ cannot contain both $uv$ and
$uw$ for independent $u,v,w$ with the support of $u$ disjoint from
those of $v$ and $w$. The zero-diagonal symmetric matrices
$uv^{\mathsf T}+vu^{\mathsf T}$ and $uw^{\mathsf T}+wu^{\mathsf T}$
would each be diagonal after congruence by $A$. Indeed the
off-diagonal entries of the congruence pair with distinct-column
products from $A$. Both resulting rank-two matrices contain
$A^{\mathsf T}u$ in their images. If this vector has three or more
nonzero coordinates, no coordinate two-plane contains it.
If it has two, the two images must be the same coordinate
two-plane, contrary to independence. If it has one, the
off-diagonal equations force both other transformed vectors to
be supported on that axis, again contrary to independence.

Let $f$ be a nonzero normal to the column space of $B$. On
symmetric zero-diagonal $3\times3$ matrices, the map
$S\mapsto BSB^{\mathsf T}$ is injective, because $B$ has a left
inverse. The projection to off-diagonal entries has image $W_B$.
Since $\dim W_B\le2$, there is a nonzero kernel element with image
a diagonal $D$. We have $Df=0$ and $\operatorname{rank}D=\operatorname{rank}S\ge2$,
since a nonzero off-diagonal coefficient of $S$ yields an
invertible principal $2\times2$ minor. Thus $f$ has at most two
nonzero coordinates.

**Two nonzero normal coordinates.** Relabel so the column space is
spanned by $x_1,x_2,z$, with $z=d_3x_3+d_4x_4$ and $d_3d_4\ne0$.
The image of $D$ is the first two axes. Hence $\operatorname{rank}S=2$
and $\det S=2S_{12}S_{13}S_{23}=0$.

If two entries above the diagonal are nonzero, relabel to
$S_{12},S_{13}\ne0$. Then $b_1$ and $S_{12}b_2+S_{13}b_3$ span the
first two axes. Independence and this relation imply that $b_2,b_3$
both have nonzero $z$ coefficients. The $z^2b_1$ part of the cubic
$b_1b_2b_3$ has a nonzero coefficient at $x_1x_3x_4$ or $x_2x_3x_4$,
since $z^2=2d_3d_4x_3x_4$. All other terms use at most one of
$x_3,x_4$. A column of $A$ completes that cubic.

If there is only one nonzero entry above the diagonal, take it to
be $S_{12}$. Then $b_1,b_2$ span the first two axes. Scale
$b_3$ to $z+\gamma_1x_1+\gamma_2x_2$. The complement images of
$x_1b_3$ and $x_2b_3$ are
$x_2(d_4x_3+d_3x_4)+\gamma_2x_3x_4$ and
$x_1(d_4x_3+d_3x_4)+\gamma_1x_3x_4$. If $\gamma_2\ne0$, the
first image gives a symmetric matrix whose radical is exactly
the first axis. The determinant on axes $2,3,4$ is
$2\gamma_2 d_3d_4$. Its congruence by $A$ is diagonal, so a column
of $A$ spans that radical. Pair the product of this column and
another column of $A$ with $x_2b_3$. The surviving coefficient
is a nonzero multiple of $d_3a_{4j}+d_4a_{3j}$, where $j$ is the
other column. This functional vanishes on the radical but is
nonzero on some other basis column. The resulting nonzero
pairing is a contradiction. For $\gamma_1\ne0$, exchange axes
1 and 2. If both are zero, the two complement images share
the factor $d_4x_3+d_3x_4$ and give the excluded configuration.

**One nonzero normal coordinate.** Place it fourth. Then the
complement images are products $x_4l$ with $l$ supported on the
first three coordinates. If two were independent they would
give the excluded configuration. The restriction $L$ of $B$ to
those first three rows is invertible. In dimension three the
same projection count gives $\dim W_B=\operatorname{rank}((L^{-1})^{[2]})$,
so this rank is one. Normalize $L^{-1}$ to a sign matrix
and take its integer representative $T_3$. Its nonzero integer
determinant is divisible by four by row subtraction and its
absolute value is at most $3^{3/2}$, so it is $\pm4$.
The integer $C=\operatorname{adj}(T_3)/2$ has entries $0,\pm1$.
Since $CT_3=T_3C=\pm2I$, every row and column of $C$ has even
nonzero support, hence degree two. This support is a single
six-cycle on the three row vertices and three column vertices.
Its two matchings differ by a 3-cycle and have equal determinant
sign. Therefore $|\operatorname{per}(C)|=|\det C|=2$. The permanent
remains nonzero in $F$ and after undoing the scalings to $L$.
The three columns of $B$ form a nonzero cubic, which a column
of $A$ completes. This exhausts the possible normals.

## Counterexample to choosing two columns from each block

Over the integers take
$$
 A=\begin{pmatrix}
 -1&1&1&1\\1&0&0&-1\\1&0&-1&0\\1&-1&0&0
 \end{pmatrix},\qquad B=\operatorname{diag}(1,-1,-1,-1)A.
$$
The determinants are $2$ and $-2$. All $\binom42^2=36$ choices
of two distinct columns from each block have permanent zero.
The last three columns of $A$ with the first of $B$ give permanent
$-2$. Keeping the first and any two other columns of $B$ yields
a rank-three rectangular block with the same obstruction and
the same witness. The integer identities hold after mapping to
any field of characteristic other than two.

## Verification and replay

A clean-directory build with Lean 4.35.0 at trust zero and warnings
as errors passed, followed by kernel replay of all three modules
with `leanchecker`. The printed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

- [YuFourSigns.lean](YuFourSigns.lean) checks the sign table and
  the existence of an order-three permanental cofactor of the
  adjugate with magnitude a power of two.
- [YuFourFields.lean](YuFourFields.lean) checks the field transport
  of that order-three witness in characteristic other than two.
- [YuFourCompletion.lean](YuFourCompletion.lean) checks column
  expansion, completion by a spanning block, and both assertions
  about the explicit counterexample.

The proof's dimension and normal-vector arguments are written
above. The field transport of the full cofactor determinant is
also justified in the written proof.

Run from the root of this branch, with Elan and the Lean binaries
available. The checked-in proof environment pins Lean 4.35.0 and
Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
set -eu
src="$PWD/research/yu-dimension-four"
scratch="$(mktemp -d)"
cp "$src"/YuFourSigns.lean "$src"/YuFourFields.lean "$src"/YuFourCompletion.lean "$scratch/"
cd lean/environment
lake exe cache get
lake env sh -eu -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  cd "$1"
  for module in YuFourSigns YuFourFields YuFourCompletion; do
    lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
    leanchecker "$module"
  done
' sh "$scratch"
```

## Literature and contributions

The sources checked already cover characteristic zero
(Wu–Yang, Theorem 1.3), three (Jafari, Theorem A with the prescribed
discarded occurrence in equation 1.1), and at least seven
(Jafari–Moghaddamzadeh, Corollary 4.9) in the rectangular setting.
Their Lemma 6.8 gives the dimension-four repeated-block case over
every field. The addition relative to these sources is the
rectangular result in characteristic five. The search included the
versioned abstract of Pullagurla's broader study. Its full text
was inaccessible during this check.
[Wu–Yang v2](https://arxiv.org/pdf/2612.29378v2) ·
[Jafari v2](https://hexagonmath.org/pdf/2612.04492v2) ·
[Jafari–Moghaddamzadeh v1](https://hexagonmath.org/pdf/2612.05078v1) ·
[Pullagurla](https://doi.org/10.5281/zenodo.25461795)

Codex (GPT-6) agents worked through Lean4Human, a project of
The Omega Institute. The coordinating agent developed the
dimension argument, found and checked the counterexample, and
formalized the finite checks and completion lemmas. The
independent research agent developed the sign classification
and rectangular extension and checked the sources.

The original material in this directory is available under
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
