# Supplementary exact results

Supplement to the article *The Average Cost of Gradient Search Trees on Random Binary Words* by Alexei A. Fedotov,
Fedor A. Fedotov and Mariia A. Fedotova. Theorem 3.4, Proposition 4.1 and Corollary 4.2 are statements of the article.
Statements numbered with the prefix S are proved here.

## Contents

1. [Definitions](#1-definitions)
2. [The path formula](#2-the-path-formula): [Lemma S2.1](#lemma-s2-1), [Proposition S2.2](#proposition-s2-2),
   [equation (S1)](#equation-s1), [Remark S2.3](#remark-s2-3)
3. [Dense and near-dense tables](#3-dense-and-near-dense-tables): [Proposition S3.1](#proposition-s3-1),
   [Proposition S3.2](#proposition-s3-2), [Remark S3.3](#remark-s3-3)
4. [Exact computations](#4-exact-computations): [formulas for m ≤ 13](#exact-formulas-for-m--13),
   [values for n ≤ 6](#exact-values-for-n--6), [Lemmas S4.1–S4.4](#auxiliary-properties),
   [Remark S4.5](#remark-s4-5)
5. [Implementation and reproducibility](#5-implementation-and-reproducibility)
6. [Lean formalization](#6-lean-formalization)
7. [References](#references)

## 1. Definitions

A *table* is an $`n\times m`$ binary matrix with distinct columns; rows may repeat. Let $`\mathcal A_{n,m}`$ be the set
of tables; throughout, $`2\le m\le2^n`$. Write $`(x)_m=x(x-1)\cdots(x-m+1)`$. The elements of $`\{0,1\}^n`$ are
*words*. A table is an ordered choice of $`m`$ distinct words as columns, so $`|\mathcal A_{n,m}|=(2^n)_m`$.

A *search tree* on a table is a binary tree whose forks are labelled by rows and whose leaves are the single columns.
The *candidate set* of a fork or a leaf is the set of columns at the leaves below it. A fork sends each column of its
candidate set to the child given by the column's entry in its row. For a binary tree $`K`$ with $`m`$ leaves,
numbered $`1,\dots,m`$, let $`L_j(K)`$ be the depth of leaf $`j`$. The *cost* of $`K`$ is
$`C(K)=\frac1m\sum_{j=1}^mL_j(K)`$. For a search tree, leaf $`j`$ is the leaf of column $`j`$.

The *quality* of a row on a set $`S`$ of $`s`$ columns is $`\min(k,s-k)`$, where $`k`$ is the number of ones of the
row in $`S`$. The *gradient search tree* $`G`$ of Ryabko and Fedotov [[2]](#references) tests, at each fork with
candidate set $`S`$, the first row (in row order) of largest quality on $`S`$. Two distinct columns differ in some row,
so on a table every fork of $`G`$ splits its candidate set. The *average cost* of $`G`$ is

```math
C_{\mathrm{avg}}(n,m;G)=\frac1{(2^n)_m}\sum_{A\in\mathcal A_{n,m}}C(G(A)).
```

Put $`\ell=\lfloor\log_2m\rfloor`$. The minimum cost among all binary trees with $`m`$ leaves is
$`C_{\min}(m)=\ell+2-2^{\ell+1}/m`$. A binary tree $`K`$ with $`m`$ leaves has *excess* $`X(K)=C(K)-C_{\min}(m)\ge0`$
and *total excess* $`x(K)=mX(K)=\sum_jL_j(K)-mC_{\min}(m)`$, an integer. The *average excess* is
$`X_{\mathrm{avg}}(n,m;G)=C_{\mathrm{avg}}(n,m;G)-C_{\min}(m)`$.

*Row types.* Two rows have the same *row type* if they are equal or complementary. There are $`M=2^{m-1}`$ row types,
including one consisting of the two constant rows. A tuple of row types *separates* the columns if every two columns
differ in a row of one of its row types. For $`k\ge1`$ let $`\mathcal T_k`$ be the set of ordered $`k`$-tuples of
distinct row types that separate the columns. For $`T\in\mathcal T_k`$, $`G(T)`$ is the tree $`G`$ builds from
representatives of the row types of $`T`$ in their given order; its cost does not depend on the choice of
representatives. Put $`B_k=\sum_{T\in\mathcal T_k}X(G(T))`$, and let $`S(n,k)`$ be the Stirling number of the second
kind. For $`n\ge1`$ and $`m\le2^n`$, Proposition 4.1 of the article gives

```math
\begin{gathered}
X_{\mathrm{avg}}(n,m;G)=\frac{N_m(n)}{(2^n)_m},\qquad N_m(n)=2^n\sum_{k=1}^{M}B_kS(n,k)=\sum_{j=1}^{M}a_j(2j)^n,\\
a_j=\sum_{k\ge j}(-1)^{k-j}\binom kj\frac{B_k}{k!}.
\end{gathered}
```

Here $`B_k\ge0`$, and all $`B_k`$ vanish if $`m\le3`$. For $`m\ge4`$, let $`J`$ be the largest $`k`$ with $`B_k\gt 0`$;
then $`m-1\le J\lt M`$, $`a_J=B_J/J!\gt 0`$ and $`a_j=0`$ for $`j\gt J`$. Corollary 4.2 of the article gives
$`X_{\mathrm{avg}}(n,m;G)=A_mr_m^n\bigl(1+O_m(\theta_m^n)\bigr)`$ as $`n\to\infty`$, with $`A_m=a_J`$,
$`r_m=J/2^{m-1}`$ and $`\theta_m=(J-1)/J`$.

## 2. The path formula

The columns are exchangeable, so the average cost is the average depth of the leaf of column $`1`$, the number of
forks on its root path. We count these forks by a sum over the sequences of candidate set sizes and of tested row
indices on the path. Once the candidate sets and the tested row indices are fixed, the path imposes conditions on the
bits within each row. Distinct columns impose a condition on the bits across rows; we account for it by
inclusion–exclusion. Let $`\mathcal P_m`$ be the set of set partitions of $`\{1,\dots,m\}`$. For $`p\in\mathcal P_m`$,
with blocks $`P\in p`$, put $`\mu(p)=\prod_{P\in p}(-1)^{|P|-1}(|P|-1)!`$.

The following lemma uses Möbius inversion on the lattice of set partitions to enforce the distinctness of columns.
Interchanging the order of summation then reduces the count to independent choices of the rows.

<a id="lemma-s2-1"></a>
**Lemma S2.1** (counting distinct columns). Let $`R_1,\dots,R_n\subseteq\{0,1\}^m`$. For $`p\in\mathcal P_m`$ and
$`1\le i\le n`$, let $`r_i(p)`$ be the number of rows in $`R_i`$ that are constant on every block of $`p`$. The number
of $`n\times m`$ matrices with distinct columns and row $`i`$ in $`R_i`$ for each $`i`$ is

```math
\sum_{p\in\mathcal P_m}\mu(p)\prod_{i=1}^nr_i(p).
```

*Proof.* We use the Möbius function of the lattice of set partitions [[1]](#references). Order $`\mathcal P_m`$ by
refinement: $`p\preceq q`$ if every block of $`p`$ is contained in a block of $`q`$. As $`\mu(p)`$ is the Möbius
function of $`\mathcal P_m`$ from its least element, for every $`\sigma\in\mathcal P_m`$ the sum $`\sum_{p\preceq\sigma}\mu(p)`$ is $`1`$ if all blocks of $`\sigma`$ are
singletons, and $`0`$ otherwise.

For a matrix $`A`$, let $`A_i`$ be its row $`i`$, and let $`\sigma(A)`$ be the partition of $`\{1,\dots,m\}`$ into
classes of equal columns. Every row of $`A`$ is constant on each block of $`p`$ exactly when $`p\preceq\sigma(A)`$. So
the sum of $`\mu(p)`$ over these $`p`$ is $`1`$ if the columns of $`A`$ are distinct and $`0`$ otherwise. Summing over
all $`A`$ with $`A_i\in R_i`$ for each $`i`$ and interchanging the order of summation, the number of matrices in the
lemma is

```math
\sum_A\sum_{p\preceq\sigma(A)}\mu(p)=\sum_{p\in\mathcal P_m}\mu(p)\sum_{A:\,p\preceq\sigma(A)}1.
```

For fixed $`p`$, let $`R_i(p)`$ be the set of rows in $`R_i`$ that are constant on every block of $`p`$, so
$`|R_i(p)|=r_i(p)`$. The condition $`p\preceq\sigma(A)`$ holds exactly when $`A_i\in R_i(p)`$ for each $`i`$, and so

```math
\sum_{A:\,p\preceq\sigma(A)}1=\sum_{\substack{A_i\in R_i(p)\\i=1,\dots,n}}1.
```

Each row $`i`$ is chosen independently in $`r_i(p)`$ ways, so this inner sum is $`\prod_{i=1}^nr_i(p)`$, which gives
the lemma. ∎

*Paths.* A *chain* is a sequence $`\mathbf s=(s_0,\dots,s_d)`$ with $`m=s_0\gt s_1\gt \dots\gt s_d\ge2`$: the sizes of the
candidate sets on the root path of column $`1`$, down to a fork at depth $`d=d(\mathbf s)`$. Let $`\mathcal C_{m,n}`$ be
the set of chains with $`0\le d\le n-1`$. Put $`\Delta_j=s_j-s_{j+1}`$, $`q_j=\min(\Delta_j,s_{j+1})`$ for $`j\lt d`$, and
$`\Delta_d=s_d`$; so $`q_j`$ is the quality of the row tested at depth $`j`$. For each chain, fix any nested candidate
sets $`\{1,\dots,m\}=S_0\supset\dots\supset S_d\ni1`$ with $`|S_j|=s_j`$. The *cells* are the sets
$`S_j\setminus S_{j+1}`$ ($`j\lt d`$) of columns that leave the path at depth $`j`$, and $`S_d`$. Let $`\rho`$ be an
injective map $`\{0,\dots,d-1\}\to\{1,\dots,n\}`$; $`\rho(j)`$ is the row tested at depth $`j`$. Put
$`M_i=\{j:\rho(j)\lt i\}`$, the depths whose tested row comes before row $`i`$. The path imposes the following conditions
on row $`i`$, for each $`j\lt d`$. If $`i=\rho(j)`$, the row is constant on $`S_{j+1}`$ and on $`S_j\setminus S_{j+1}`$,
with different values. Otherwise its quality on $`S_j`$ is at most $`q_j`$ for $`j\in M_i`$ and less than $`q_j`$ for
$`j\notin M_i`$. As $`G`$ takes the first row of largest quality, a row after the row tested at depth $`j`$ may tie with
it, a row before it may not. Let $`R_i^\rho`$ be the set of rows that satisfy these conditions on row $`i`$, and let
$`r_i^\rho(p)`$ be the number of rows in $`R_i^\rho`$ that are constant on every block of $`p\in\mathcal P_m`$.

<a id="proposition-s2-2"></a>
**Proposition S2.2** (path formula).

```math
C_{\mathrm{avg}}(n,m;G)=\frac1{(2^n)_m}\sum_{\mathbf s\in\mathcal C_{m,n}}\Bigl(\prod_{j<d}\binom{s_j-1}{s_{j+1}-1}\Bigr)\sum_\rho\ \sum_{p\in\mathcal P_m}\mu(p)\prod_{i=1}^nr_i^\rho(p),
```

over all injective maps $`\rho`$. A chain contributes $`0`$ if for some $`j\lt d`$ either $`q_j(n-j)\lt s_j-1`$, or
$`\max(\Delta_j,s_{j+1})\gt 2^{n-j-1}`$.

*Proof.* By symmetry of the columns, $`(2^n)_m\,C_{\mathrm{avg}}(n,m;G)`$ is the sum of $`L_1`$ over
$`\mathcal A_{n,m}`$. So it counts pairs $`(A,v)`$ with $`A\in\mathcal A_{n,m}`$ and $`v`$ a fork of $`G(A)`$ whose
candidate set contains column $`1`$. Let $`v`$ be at depth $`d`$, with candidate sets $`S_0\supset\dots\supset S_d`$ of
sizes $`\mathbf s`$ on its root path and tested rows $`\rho(0),\dots,\rho(d-1)`$. There are
$`\prod_{j\lt d}\binom{s_j-1}{s_{j+1}-1}`$ choices of the candidate sets, as $`S_{j+1}`$ consists of column $`1`$ and
$`s_{j+1}-1`$ of the other columns of $`S_j`$; by symmetry each contributes equally. For fixed candidate sets and
$`\rho`$, $`A`$ has this path exactly when every row $`i`$ lies in $`R_i^\rho`$. Lemma S2.1, with $`R_i=R_i^\rho`$,
counts these $`A`$, which gives the formula.

For the last claim, let $`A\in\mathcal A_{n,m}`$ have the path. The rows $`\rho(0),\dots,\rho(j-1)`$ are constant on
$`S_j`$, so at most $`n-j`$ rows are non-constant there. For each of them, choose a side of $`S_j`$ of smaller size
(either side if equal); it has at most $`q_j`$ columns. At most one column lies outside the chosen sides, as two such
columns would agree on every row. So $`s_j-1\le(n-j)q_j`$. The rows $`\rho(0),\dots,\rho(j)`$ are constant on each of
the parts $`S_j\setminus S_{j+1}`$ and $`S_{j+1}`$. So the columns of each part are distinct on the other $`n-j-1`$
rows, and each part has at most $`2^{n-j-1}`$ columns. ∎

*Types.* The formula of Proposition S2.2 sums over all set partitions of $`\{1,\dots,m\}`$; we group them by types. If
a block of $`p`$ meets the cells $`k\lt l`$, then $`r_{\rho(k)}^\rho(p)=0`$, as row $`\rho(k)`$ takes different values on
the two cells. So only the $`p`$ that consist of set partitions $`p_j`$ of the cells contribute, with
$`\mu(p)=\prod_{j\le d}\mu(p_j)`$; here $`\mu`$ of a set partition of any finite set is the same product over its
blocks. The *type* of a set partition of a cell is the partition $`\lambda`$ of the integer $`|\lambda|=\Delta_j`$
formed by its block sizes $`\lambda_1,\lambda_2,\dots`$; $`\#\lambda`$ is the number of parts and
$`\mathrm{m}_v(\lambda)`$ the multiplicity of $`v`$. There are
$`|\lambda|!\big/\prod_i\lambda_i!\prod_v\mathrm{m}_v(\lambda)!`$ set partitions of type $`\lambda`$, each with
$`\mu=(-1)^{|\lambda|-\#\lambda}\prod_i(\lambda_i-1)!`$. So their total Möbius weight is
$`c(\lambda)=(-1)^{|\lambda|-\#\lambda}|\lambda|!\big/\prod_i\lambda_i\prod_v\mathrm{m}_v(\lambda)!`$.

Given types $`\lambda_0,\dots,\lambda_d`$, split each cell into *blocks* of the sizes $`\lambda_j`$, in any way;
$`W`$ and $`U_j`$ below do not depend on the choice. Assigning one bit to each block determines a row constant on every
block. For $`M\subseteq\{0,\dots,d-1\}`$, $`W(M)`$ is the number of such rows whose quality on $`S_k`$ is at most
$`q_k`$ for $`k\in M`$ and less than $`q_k`$ for $`k\notin M`$, for all $`k\lt d`$. For $`j\lt d`$, $`U_j(M)`$ is the number
of such rows that are constant on $`S_{j+1}`$, take the other value on $`S_j\setminus S_{j+1}`$, and satisfy the
quality conditions in the definition of $`W(M)`$ for $`k\lt j`$.

A row constant on the blocks of $`p`$ is such a row, and its number of ones on $`S_k`$ is the total size of the blocks
with bit $`1`$ in the cells of $`S_k`$. So $`r_i^\rho(p)`$ depends only on the types $`\lambda_j`$ of the $`p_j`$. A
row $`i\notin\operatorname{im}\rho`$ gives $`r_i^\rho(p)=W(M_i)`$. Row $`\rho(j)`$ gives
$`r_{\rho(j)}^\rho(p)=U_j(M_{\rho(j)})`$: its quality on every later candidate set $`S_k\subseteq S_{j+1}`$ is $`0`$,
so the conditions at depths $`k\gt j`$ hold. For $`d=0`$ there is no tested row, and every row gives $`W(\emptyset)`$,
the number of all rows constant on the blocks. Summing $`\prod_j\mu(p_j)`$ over the $`p_j`$ of types $`\lambda_j`$
gives $`\prod_jc(\lambda_j)`$, so

<a id="equation-s1"></a>

```math
C_{\mathrm{avg}}(n,m;G)=\frac1{(2^n)_m}\sum_{\mathbf s\in\mathcal C_{m,n}}\Bigl(\prod_{j<d}\binom{s_j-1}{s_{j+1}-1}\Bigr)\sum_{\lambda_0,\dots,\lambda_d}\ \prod_{j\le d}c(\lambda_j)\;F_n,\tag{S1}
```

where $`\lambda_j`$ runs over the partitions of the integer $`\Delta_j`$, and
$`F_n=\sum_\rho\prod_{i\notin\operatorname{im}\rho}W(M_i)\prod_{j\lt d}U_j(M_{\rho(j)})`$; $`W`$, $`U_j`$ and $`F_n`$
depend on $`\mathbf s`$ and $`\lambda_0,\dots,\lambda_d`$.

<a id="remark-s2-3"></a>
**Remark S2.3** (integer numerator). $`T=(2^n)_m\,C_{\mathrm{avg}}(n,m;G)=\sum_{A\in\mathcal A_{n,m}}L_1(G(A))`$ is an
integer, and $`(2^n)_m\le T\le(m-1)(2^n)_m`$, as $`1\le L_1(G(A))\le m-1`$ for a tree of splitting forks. In the proof
of Proposition S2.2, the term of each chain counts the pairs $`(A,v)`$ whose fork $`v`$ has candidate sets of the
chain's sizes; so it is a nonnegative integer.

## 3. Dense and near-dense tables

A table is *dense* if $`2^n-n\le m\le2^n`$, and *near-dense* if $`m=2^n-n-1`$ or $`m=2^n-n-2`$. The *missing words* of
a table are the $`2^n-m`$ words that are not columns. The cost $`C(G(A))`$ does not depend on the order of the columns,
so it is a function of the set of missing words.

<a id="proposition-s3-1"></a>
**Proposition S3.1** (dense tables). If $`n\ge1`$ and $`2^n-n\le m\le2^n`$, then $`C(G(A))=C_{\min}(m)`$ for every
$`A\in\mathcal A_{n,m}`$; so $`C_{\mathrm{avg}}(n,m;G)=C_{\min}(m)`$.

*Proof.* The columns form $`\{0,1\}^n`$ minus a set of $`r=2^n-m\le n`$ missing words. We use induction on $`n`$. For
$`n\le2`$ every tree of splitting forks with $`m`$ leaves and depth at most $`n`$ has cost $`C_{\min}(m)`$. Let
$`n\ge3`$. Row $`i`$ splits the columns into $`a=2^{n-1}-r_0`$ and $`b=2^{n-1}-r_1`$ columns, where $`r_0+r_1=r`$
count the missing words with $`0`$ and with $`1`$ in coordinate $`i`$. So the quality of row $`i`$ is
$`\min(a,b)=2^{n-1}-\max(r_0,r_1)=2^{n-1}-r+\min(r_0,r_1)`$. Hence the row $`G`$ takes maximizes $`\min(r_0,r_1)`$ and
minimizes $`\max(r_0,r_1)`$. If $`r\ge2`$, two missing words differ in some coordinate, so some row has
$`\max(r_0,r_1)\le r-1`$. Hence the row $`G`$ takes has $`r_0,r_1\le\max(r-1,1)\le n-1`$. Delete this row, which is
constant on each child, and keep the order of the other rows. This gives two tables with $`n-1`$ rows: $`\{0,1\}^{n-1}`$
minus $`r_0`$ and minus $`r_1`$ words, both at most $`n-1`$. The subtrees of $`G(A)`$ at the two children are the trees
of $`G`$ on these tables, as the deleted row has quality $`0`$ there. So by induction $`G`$ costs $`C_{\min}(a)`$ and
$`C_{\min}(b)`$ there. As $`r_0,r_1\le n-1\le2^{n-2}`$, we have $`2^{n-2}\le a,b\le2^{n-1}`$, and
$`C_{\min}(s)=n-2^{n-1}/s`$ for $`2^{n-2}\le s\le2^{n-1}`$. So

```math
C(G(A))=1+\frac{aC_{\min}(a)+bC_{\min}(b)}m=n+1-\frac{2^n}m=C_{\min}(m),
```

as $`2^{n-1}\le m\le2^n`$. ∎

<a id="proposition-s3-2"></a>
**Proposition S3.2** (near-dense tables). If $`n\ge3`$ and $`m=2^n-n-1`$, then

```math
X_{\mathrm{avg}}(n,m;G)=\frac{2^n}{m\binom{2^n}{n+1}}.
```

If $`n\ge4`$ and $`m=2^n-n-2`$, then

```math
X_{\mathrm{avg}}(n,m;G)=\frac{2^{n-2}(3^n-2n-1)}{m\binom{2^n}{n+2}}.
```

*Proof.* The columns form $`\{0,1\}^n`$ minus a set $`R`$ of $`r=2^n-m`$ missing words. As $`C(G(A))`$ does not depend
on the order of the columns, $`X_{\mathrm{avg}}(n,m;G)`$ is the mean of $`x(R)/m`$ over the $`\binom{2^n}r`$ sets
$`R`$. Here $`x(R)=x(G(A_R))`$, and $`A_R`$ is a table whose columns are the words not in $`R`$, in any order. Use
$`r_0,r_1,a,b`$ for the row $`G`$ takes, as in the proof of Proposition S3.1. If $`2^{n-2}\le a,b\le2^{n-1}`$, then
$`mC_{\min}(m)=m+aC_{\min}(a)+bC_{\min}(b)`$. The root adds $`1`$ to the depth of every leaf, so
$`mC(G(A_R))=m+aC(K_a)+bC(K_b)`$ for the subtrees $`K_a,K_b`$ of the children. Subtracting gives
$`x(R)=x(K_a)+x(K_b)`$, the sum of the total excesses of the two children. A child with at most $`n-1`$ missing words
has total excess $`0`$, by Proposition S3.1 in dimension $`n-1`$.

Let $`r=n+1`$. If the row $`G`$ takes has $`\min(r_0,r_1)\ge2`$, then $`r_0,r_1\le n-1`$ and $`a,b\ge2^{n-2}`$, so
$`x(R)=0`$. Otherwise, as $`G`$ maximizes $`\min(r_0,r_1)`$, every row separates at most one word of $`R`$ from the
others. Let $`c`$ be the word of majority bits of $`R`$. In each coordinate at most one word of $`R`$ differs from
$`c`$, so the sets of coordinates in which the words of $`R`$ differ from $`c`$ are pairwise disjoint. At most one of
these $`n+1`$ sets is empty, as the words are distinct. So the other $`n`$ are disjoint nonempty subsets of the $`n`$
coordinates, that is, the $`n`$ single coordinates: $`R`$ is the Hamming ball of radius $`1`$ around $`c`$. For
$`n\ge3`$ the centre of a ball is its word of majority bits, so there are $`2^n`$ balls, one for each centre. For a
ball every row has $`\min(r_0,r_1)=1`$, and $`G`$ takes row $`1`$. One child is $`\{0,1\}^{n-1}`$ minus a ball of
radius $`1`$, the other is $`\{0,1\}^{n-1}`$ minus one word. Indeed, the $`n`$ words of the ball with the bit $`c_1`$
in row $`1`$ form a ball of radius $`1`$ on the other rows. For $`n\ge4`$, $`a=2^{n-1}-n`$ and $`b=2^{n-1}-1`$ lie in
$`[2^{n-2},2^{n-1}]`$. So $`x(R)`$ equals the total excess of a ball of radius $`1`$ in dimension $`n-1`$. For $`n=3`$
the four columns form the ball around the complement of $`c`$. Every row separates one column from the other three, so
the tree has successive splits $`1:3`$, $`1:2`$ and $`1:1`$, with leaf depths $`1,2,3,3`$. Hence
$`x(R)=1+2+3+3-4C_{\min}(4)=1`$. So, by induction on $`n`$, $`x(R)=1`$ for each ball, which gives the first formula.

Let $`r=n+2`$ and $`n\ge4`$. Some row has $`\min(r_0,r_1)\ge2`$. Otherwise, as above, the words of $`R`$ differ from
the word of majority bits in disjoint sets of coordinates, at most one of them empty; so $`R`$ has at most $`n+1`$
words, contrary to $`r=n+2`$. If the row $`j`$ that $`G`$ takes has $`\min(r_0,r_1)\ge3`$, then $`r_0,r_1\le n-1`$ as
$`r_0+r_1=n+2`$, and $`a,b\ge2^{n-1}-(n-1)\ge2^{n-2}`$. So both children have total excess $`0`$, and $`x(R)=0`$.
Otherwise its $`\min(r_0,r_1)`$ is $`2`$. The side with two missing words has total excess $`0`$, and
$`a,b\ge2^{n-1}-n\ge2^{n-2}`$. By the case $`r=n+1`$ in dimension $`n-1`$, $`x(R)=1`$ if the $`n`$ missing words of
the other side form a ball, and $`x(R)=0`$ otherwise. In the first case, let $`c\in\{0,1\}^n`$ be the centre of this
ball, extended by the common bit of that side in row $`j`$. Let $`y,z`$ be the other two missing words, so
$`y_j=z_j\ne c_j`$. For a row $`i\ne j`$ exactly one word of the ball has $`i`$-th bit $`\ne c_i`$. So row $`i`$ has
$`\min(r_0,r_1)=1+d_i`$, where $`d_i\le2`$ counts the words among $`y,z`$ with $`i`$-th bit $`\ne c_i`$; indeed
$`1+d_i\le3\le n+1-d_i`$ for $`n\ge4`$. Row $`j`$ is the first row of largest $`\min(r_0,r_1)`$ exactly when
$`d_i=0`$ for $`i\lt j`$ and $`d_i\le1`$ for $`i\gt j`$. For given $`j`$ and $`c`$, which fixes the side, $`y`$ and $`z`$
agree with $`c`$ before row $`j`$ and differ from it in row $`j`$. After row $`j`$, $`(y_i,z_i)`$ is one of the three
pairs $`(c_i,c_i)`$, $`(c_i,1-c_i)`$, $`(1-c_i,c_i)`$. Of these $`3^{n-j}`$ ordered pairs $`(y,z)`$, exactly one has
$`y=z`$, namely $`y_i=z_i=c_i`$ for all $`i\gt j`$. Excluding it and dividing by $`2`$ for the order gives
$`(3^{n-j}-1)/2`$ pairs $`\{y,z\}`$. As $`R`$ determines $`j`$, the ball and $`c`$,

```math
\#\{R:x(R)=1\}=2^n\sum_{j=1}^n\frac{3^{n-j}-1}2=2^{n-2}(3^n-2n-1),
```

and $`x(R)=0`$ for the other sets $`R`$. This gives the second formula. ∎

<a id="remark-s3-3"></a>
**Remark S3.3.** The first formula of Proposition S3.2 is positive, so the bound $`m\ge2^n-n`$ of Proposition S3.1 is
sharp for every $`n\ge3`$. Proposition 4.1 of the article gives $`X_{\mathrm{avg}}(n,m;G)=0`$ for $`m\le3`$. With
Propositions S3.1 and S3.2, this gives $`C_{\mathrm{avg}}(n,m;G)`$ in closed form for every $`2^n-n-2\le m\le2^n`$.

## 4. Exact computations

The repository gradient-key-impl [[3]](#references) gives the exact formulas of Proposition 4.1 for every
$`2\le m\le13`$ and the exact values of $`C_{\mathrm{avg}}(n,m;G)`$ for every $`1\le n\le6`$. Every number there is an
exact rational. Section 5 lists the programs and the commands that produce them.

### Exact formulas for m ≤ 13

For each $`2\le m\le13`$, the file `data/small/formula_m<m>.json` gives all nonzero coefficients $`a_j`$ of
$`N_m(n)`$. With them, $`X_{\mathrm{avg}}(n,m;G)=N_m(n)/(2^n)_m`$ for every $`n`$ with $`m\le2^n`$. The file
`data/small/formulas.md` lists the $`a_j`$ and, for $`4\le m\le13`$, the leading terms $`J`$, $`A_m`$ and $`r_m`$ of
Corollary 4.2. All $`a_j`$ vanish for $`m\le3`$. For example,

```math
N_4(n)=-\tfrac34\,2^n+2\cdot4^n-\tfrac32\,6^n+\tfrac14\,10^n,
```

so $`X_{\mathrm{avg}}(3,4;G)=N_4(3)/(8)_4=48/1680=1/35`$, the first formula of Proposition S3.2 at $`n=3`$.

The coefficients are computed as follows (`src/python/gradient_key/small_formulas.py`, function `formula_for`).

1. The path-formula engine `gradient_bound formula-all` computes $`T=(2^n)_m\,C_{\mathrm{avg}}(n,m;G)`$ (Remark S2.3)
   for every $`n\le M+e-1`$ with $`m\le2^n`$, where $`e=6`$ for $`m=9,10`$ and $`e=8`$ otherwise. This gives
   $`N_m(n)=T-(2^n)_mC_{\min}(m)`$.
2. For $`0\le n\lt \lceil\log_2m\rceil`$, $`N_m(n)=0`$ by [Lemma S4.2](#lemma-s4-2).
3. By [Lemma S4.3](#lemma-s4-3), the values $`N_m(0),\dots,N_m(M-1)`$ determine $`a_1,\dots,a_M`$. The program solves
   this Vandermonde system by Lagrange interpolation on the nodes $`2,4,\dots,2M`$, in rational arithmetic.
4. The program checks the resulting $`N_m(n)`$ against the engine at the $`e`$ further values $`n=M,\dots,M+e-1`$.

The tests (`tests/test_small_formulas.py`) also compare the formulas with the brute force of `data/gradient-bound/exact.csv`
and with the path-formula values of `data/gradient-bound/exact_formula.csv`. For $`m=4`$ they compare
the fitted $`a_j`$ with the $`a_j`$ computed from the $`B_k`$ by enumerating the ordered tuples of row types.

### Exact values for n ≤ 6

For every $`1\le n\le6`$ and $`2\le m\le2^n`$, 120 pairs in all, `data/small/fixed_n.csv` gives
$`X_{\mathrm{avg}}(n,m;G)`$ as a reduced fraction. The file `data/small/exact_values.md` lists the exact values with
their sources. The sources are:

- the closed forms of Proposition S3.1, Proposition S3.2 and, for $`m\le3`$, Proposition 4.1, for
  $`m\ge2^n-n-2`$;
- the formulas above, for $`m\le13`$;
- the path-formula engine `gradient_bound formula` (`data/gradient-bound/exact_formula.csv`), for every pair with
  $`n\le5`$ and for $`n=6`$, $`m\le53`$;
- the enumeration of the missing words `gradient_complement` (`data/gradient-bound/exact_complement.csv`), for
  $`n=6`$, $`52\le m\le55`$; it uses [Lemma S4.4](#lemma-s4-4).

Where two sources give a value for the same pair, the values agree; the generator of `exact_values.md` and the tests
check this. The brute force `gradient_bound exact` enumerates all sets of $`m`$ columns. It gives the 48 pairs of
`data/gradient-bound/exact.csv` ($`n\le7`$, $`m\le16`$), which agree with the other sources.

### Auxiliary properties

Proposition 4.1 defines $`N_m(n)`$ for $`n\ge1`$ with $`m\le2^n`$. For every $`n\ge1`$ put
$`N_m(n)=2^n\sum_{k=1}^MB_kS(n,k)`$, and put $`N_m(0)=\sum_{j=1}^Ma_j`$. Inserting
$`S(n,k)=\frac1{k!}\sum_{j=0}^k(-1)^{k-j}\binom kjj^n`$ gives $`N_m(n)=\sum_{j=1}^Ma_j(2j)^n`$ for every $`n\ge0`$, as
$`0^n=0`$ for $`n\ge1`$.

<a id="lemma-s4-1"></a>
**Lemma S4.1.** The $`B_k`$ are integers; hence the $`a_j`$ are rational.

*Proof.* Column permutations map $`\mathcal T_k`$ to itself and permute the leaf depths. So, by column symmetry,
$`B_k=\sum_{T\in\mathcal T_k}L_1(G(T))-|\mathcal T_k|\,C_{\min}(m)`$. Column permutations act freely on the
$`2^k|\mathcal T_k|`$ tables formed by representatives of the row types of $`T\in\mathcal T_k`$, as their columns are
distinct. So $`m!`$ divides $`2^k|\mathcal T_k|`$. Hence the odd part of $`m`$, the denominator of $`C_{\min}(m)`$,
divides $`|\mathcal T_k|`$, and $`|\mathcal T_k|\,C_{\min}(m)`$ is an integer. ∎

<a id="lemma-s4-2"></a>
**Lemma S4.2.** (a) $`N_m(n)=0`$ for $`1\le n\lt \lceil\log_2m\rceil`$. (b) $`N_m(0)=0`$.

*Proof.* (a) As $`n\lt \lceil\log_2m\rceil`$, $`2^n\lt m`$. For $`k\le n`$, representatives of $`k`$ row types give each
column a word of $`\{0,1\}^k`$, and $`2^k\lt m`$; so no $`k`$-tuple separates the columns, and $`B_k=0`$. For $`k\gt n`$,
$`S(n,k)=0`$. So every term of $`N_m(n)=2^n\sum_kB_kS(n,k)`$ vanishes.

(b) By the definition of $`a_j`$ and $`\sum_{j=0}^k(-1)^{k-j}\binom kj=0`$ for $`k\ge1`$,

```math
N_m(0)=\sum_{j=1}^Ma_j=\sum_{k=1}^M\frac{B_k}{k!}\sum_{j=1}^k(-1)^{k-j}\binom kj=-\sum_{k=1}^M(-1)^k\frac{B_k}{k!}.
```

Let $`b_k`$ be the sum of $`X(G(T))`$ over the $`T\in\mathcal T_k`$ that do not contain the constant row type, and
$`b_0=0`$. The constant row type has quality $`0`$ on every candidate set, so it never changes the tree. Removing it
from a tuple of $`\mathcal T_{k+1}`$ that contains it gives a tuple of $`\mathcal T_k`$ without it. Conversely, each
such tuple of $`\mathcal T_k`$ gives $`k+1`$ tuples of $`\mathcal T_{k+1}`$, one for each place of the constant row
type. Hence $`B_{k+1}=b_{k+1}+(k+1)b_k`$ for $`k\ge0`$. Also $`b_M=0`$, as only $`M-1`$ row types are not constant. So

```math
\sum_{k=1}^M(-1)^k\frac{B_k}{k!}=\sum_{k=1}^{M}(-1)^k\frac{b_k}{k!}+\sum_{k=1}^{M}(-1)^k\frac{b_{k-1}}{(k-1)!}=-b_0=0.
```

∎

<a id="lemma-s4-3"></a>
**Lemma S4.3.** The values $`N_m(0),\dots,N_m(M-1)`$ determine $`a_1,\dots,a_M`$.

*Proof.* The equations $`N_m(n)=\sum_{j=1}^Ma_j(2j)^n`$, $`0\le n\le M-1`$, form a linear system for
$`a_1,\dots,a_M`$ with the Vandermonde matrix $`\bigl((2j)^n\bigr)`$. Its nodes $`2,4,\dots,2M`$ are distinct, so the
matrix is invertible. ∎

By Lemma S4.2 and Proposition 4.1, $`N_m(n)=0`$ for $`0\le n\lt \lceil\log_2m\rceil`$, and
$`N_m(n)=(2^n)_m\,X_{\mathrm{avg}}(n,m;G)`$ for $`n\ge\lceil\log_2m\rceil`$.

<a id="lemma-s4-4"></a>
**Lemma S4.4** (missing words that contain $`0`$). Let $`1\le r=2^n-m`$. For a set $`R`$ of $`r`$ words, let $`D(R)`$
be the sum of the leaf depths of $`G(A_R)`$, where the columns of the table $`A_R`$ are the words not in $`R`$. Then the
mean of $`D(R)`$ over all such sets $`R`$ equals its mean over those that contain the word $`0`$.

*Proof.* Complementing a row keeps every quality and only swaps the children of the forks that test this row. Let
$`\oplus`$ be coordinatewise addition modulo $`2`$; the map $`w\mapsto w\oplus v`$ complements the rows $`i`$ with
$`v_i=1`$. So $`D(R\oplus v)=D(R)`$. The map $`(R,w)\mapsto(R\oplus w,w)`$, with $`w\in R`$, is a bijection onto the
pairs $`(R',w)`$ with $`0\in R'`$ and $`w\in\{0,1\}^n`$. Each $`R`$ occurs in $`r`$ pairs on the left and each $`R'`$
in $`2^n`$ pairs on the right, and the map keeps $`D`$. So
$`r\sum_RD(R)=2^n\sum_{R'\ni0}D(R')`$. There are $`\binom{2^n}r`$ sets $`R`$ and
$`\binom{2^n-1}{r-1}=\frac r{2^n}\binom{2^n}r`$ sets $`R'`$, so the two means are equal. ∎

Hence $`C_{\mathrm{avg}}(n,m;G)`$ is the mean of $`D(R)/m`$ over the $`\binom{2^n-1}{r-1}`$ sets $`R`$ that contain the
word $`0`$; `gradient_complement` enumerates these sets.

### Maximum length

<a id="remark-s4-5"></a>
**Remark S4.5.** The counting in the proof of Proposition 4.1 needs only that the leaf depths of $`G(A)`$ are
determined by the row types in order of first appearance. So it applies to the maximum length $`L_{\max}=\max_jL_j`$. Let
$`L^{\max}_{\mathrm{avg}}(n,m;G)`$ be the average of $`L_{\max}(G(A))`$ over $`\mathcal A_{n,m}`$. Define
$`B^{\max}_k`$, $`a^{\max}_j`$ and $`N^{\max}_m(n)`$ as $`B_k`$, $`a_j`$ and $`N_m(n)`$, with
$`L_{\max}-\lceil\log_2m\rceil`$ in place of $`X`$. Then, for $`n\ge1`$ and $`m\le2^n`$,

```math
L^{\max}_{\mathrm{avg}}(n,m;G)-\lceil\log_2m\rceil=\frac{N^{\max}_m(n)}{(2^n)_m},\qquad N^{\max}_m(n)=2^n\sum_{k=1}^MB^{\max}_kS(n,k)=\sum_{j=1}^Ma^{\max}_j(2j)^n.
```

Every binary tree with $`m`$ leaves has a leaf at depth at least $`\lceil\log_2m\rceil`$, so $`B^{\max}_k\ge0`$.

## 5. Implementation and reproducibility

The repository gradient-key-impl [[3]](#references) (MIT licence) holds this document, the programs, the data and the
tests.

- `src/cpp/gradient_bound.cpp`: `formula` and `formula-all` evaluate the path formula (Proposition S2.2, equation (S1))
  chain by chain, as residues modulo 62-bit primes; `formula-all` gives every $`n\le n_{\max}`$ in one pass. `exact`
  is the brute force over all $`m`$-subsets of $`\{0,1\}^n`$.
- `src/cpp/gradient_complement.cpp`: the enumeration of the sets of missing words that contain the word $`0`$
  ([Lemma S4.4](#lemma-s4-4)), for $`n\le6`$.
- `src/cpp/gradient_enum.cpp`: an enumeration of all $`n\times m`$ binary matrices, independent of the other engines.
- `src/python/gradient_key/gradient_bound.py`: the Python path formula and brute force, and the Chinese remainder step.
  It combines the residues modulo all primes but the last; the last prime checks the result. The value $`T`$ must lie
  in $`[(2^n)_m,(m-1)(2^n)_m]`$ ([Remark S2.3](#remark-s2-3)) and below the product of the other primes.
- `src/python/gradient_key/small_formulas.py`: the fit of the $`a_j`$ and the Markdown files of `data/small/`.
- `scripts/`: the commands that regenerate the data; `tests/`: the checks; `data/gradient-bound/SHA256SUMS`: the
  checksums of the data of `data/gradient-bound/`.

Build and test:

```sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt -e '.[dev]'
cmake -S src/cpp -B build/cpp -G Ninja -DCMAKE_CXX_COMPILER=clang++ && cmake --build build/cpp
.venv/bin/python -m pytest -q
```

Regenerate the data:

```sh
.venv/bin/python scripts/small_formulas_data.py 13           # formula_m2.json ... formula_m13.json; fixed_n.csv for n <= 5
.venv/bin/python scripts/gradient_bound_data.py exact <threads>  # data/gradient-bound/exact.csv, exact_formula.csv
.venv/bin/python scripts/complement_data.py 6 52 53 54 55     # data/gradient-bound/exact_complement.csv
.venv/bin/python scripts/small_formulas_data.py fixed 6      # the row n = 6 of fixed_n.csv from the stored values
.venv/bin/python scripts/small_formulas_data.py md           # data/small/formulas.md and exact_values.md
```

The data were produced on x86_64 with GCC 15.2.0 and Clang, glibc 2.43, CMake 3.28 or later and Python 3.14.4;
`requirements.txt` pins the Python packages.

## 6. Lean formalization

The repository gradient-key-lean [[4]](#references), at commit
[`17e332e`](https://github.com/leshikus/gradient-key-lean/tree/17e332eb3c9dc119bac19def893dd7afe7b4c199) (MIT licence),
proves the results below in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`). Its CI runs `lake build`, the theorem checkers
`Section3/Check3.lean` and `Section4/Check.lean`, the audit `ci/AuditAll.lean` of the axioms of every declaration, and
`ci/check_proofs.py`. Every declaration of the project depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`, and the checks find no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide` outside comments.

The Lean model is the one of Section 1: `Table n m = Fin n → Fin m → Bool`, `DistinctColumns`, `greedyRow` (the first
row of largest quality), `leafDepth`, `cost`, `tG n m` for $`C_{\mathrm{avg}}(n,m;G)`$ and `completeCost m` for the
closed form of $`C_{\min}(m)`$. Each Lean theorem has the hypotheses of the statement it proves. Directory and
declaration names keep an earlier numbering of the article;
`FORMALIZATION_STATUS.md` there maps every result to its declarations.

| Result | Lean declarations | Files (in `Section3/` unless stated) |
|---|---|---|
| Lemmas 3.1–3.3 and Theorem 3.4 of the article | `theorem_4_4`; the lemmas: `Section4/STATUS.md` | `Section4/Theorem44.lean` |
| Proposition 4.1 | `prop_small_m`, `prop32_stirling_form`, `Bint_nonneg`, `Bint_small`, `J_bounds`, `coeffA_J` | `SmallM.lean`, `SmallItems.lean` |
| Corollary 4.2 | `cor_exp` | `Asymptotic.lean` |
| $`C_{\mathrm{avg}}(3,5;G)=C_{\min}(5)\lt C_{\mathrm{avg}}(4,5;G)`$ (end of Section 4 of the article) | `strict_five` | `StrictFive.lean` |
| [Lemma S2.1](#lemma-s2-1) | `card_valid_with_row_constraints` | `PathMobius.lean` |
| [Proposition S2.2](#proposition-s2-2) | `prop_path_formula_sets`; the last claim: `prop_path_prune` | `PathFormula.lean`, `PathPrune.lean` |
| [Equation (S1)](#equation-s1) | `prop_path_formula` | `PathFormula.lean` |
| [Remark S2.3](#remark-s2-3): $`T`$ is an integer; the chain terms are nonnegative integers | `tG_scaled_natural`; `chain_term_natural` | `Interpolation.lean`, `PathFormula.lean` |
| [Proposition S3.1](#proposition-s3-1) | `prop_dense_cost`, `prop_dense` | `Dense.lean` |
| [Proposition S3.2](#proposition-s3-2) | `prop_near_dense_one`, `prop_near_dense_two` | `NearDense.lean`, `NearDense2.lean` |
| [Lemma S4.1](#lemma-s4-1) | `Bk_integer`, `coeffA_rational` | `BkInteger.lean` |
| [Lemma S4.2](#lemma-s4-2) | `numer_eq_zero_of_two_pow_lt`, `numer_zero` | `SmallItems.lean`, `NumerZero.lean` |
| [Lemma S4.3](#lemma-s4-3) | `coeffA_determined`, `coeffA_determined_samples` | `Interpolation.lean` |
| [Lemma S4.4](#lemma-s4-4) | `missing_mean_eq` | `Translation.lean` |
| [Remark S4.5](#remark-s4-5) | `prop_max_length`, `prop_max_length_stirling` | `MaxLength.lean` |
| The 41 values of `fixed_n.csv` given by Proposition 4.1 ($`m\le3`$) and Propositions S3.1, S3.2 | `exact_n<n>_m<m>` | `ExactAnalytic.lean` |

The other values of Section 4 come from the programs of Section 5.

## References

1. R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd edn., Cambridge Studies in Advanced Mathematics 49,
   Cambridge University Press, Cambridge, 2012. https://doi.org/10.1017/CBO9781139058520
2. B. Ya. Ryabko, A. A. Fedotov, Investigation of the gradient method for constructing taxonomic keys close to optimal,
   *Vychislitel'nye Tekhnologii (Computational Technologies)* 5(1), 106–115 (2000). In Russian.
3. gradient-key-impl: code, data and this document, MIT licence. https://github.com/leshikus/gradient-key-impl
4. gradient-key-lean: Lean 4 formalization, MIT licence. https://github.com/leshikus/gradient-key-lean
