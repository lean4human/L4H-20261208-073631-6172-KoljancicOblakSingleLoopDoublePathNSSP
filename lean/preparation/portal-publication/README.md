# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Non-Symmetric Strong Spectral Property of Double Paths with a Single Loop (Koljančić–Oblak, Problem 1.6)

## Original statement

    For a positive integer $n$ and a position $k\in\{1,\ldots,n\}$, take the path on $1,\ldots,n$, put an arc in each direction between consecutive vertices, and put its only loop at $k$. A real $n\times n$ matrix $A=(a_{ij})$ realizes this pattern exactly when
    $$
    a_{ij}\ne 0\quad\Longleftrightarrow\quad |i-j|=1\ \text{or}\ i=j=k.
    $$
    A realizing matrix has the non-symmetric strong spectral property (nSSP) if every real $n\times n$ matrix $X=(x_{ij})$ satisfying
    $$
    a_{ij}x_{ij}=0\ \text{for all }i,j,\qquad AX^{\mathsf T}-X^{\mathsf T}A=0
    $$
    is zero.
    
    The pattern requires nSSP if every realization has it, allows nSSP if at least one realization has it, and only allows nSSP if it has both a realization with nSSP and a realization without it. Prove the following classification for every $(n,k)$ in the stated range.
    
    - The pattern allows nSSP if and only if $n$ is even or $k$ is odd.
    - It requires nSSP if and only if $k=1$, $k=n$, or $n$ is even and either $k=2$ or $k+1=n$.
    - It only allows nSSP if and only if $3\le k$, $k+2\le n$, and either $n$ is even or $k$ is odd.
    - It does not allow nSSP if and only if $n$ is odd and $k$ is even.

## Source or original work

    Sara Koljančić and Polona Oblak, Combinatorial aspects of the non-symmetric Strong Spectral Property for graphs, arXiv:2604.21552v1 (23 April 2026), DOI 10.48550/arXiv.2604.21552. §5, single-loop subproblem immediately before Question 5.11, p. 22, of Problem 1.6(a)–(c), p. 3. Definitions 1.1, 1.3 and 1.5 fix the property, the quantifiers and the double path.
    
    Carptopus gives the symmetric two-arm spectral criterion and the complete allowance criterion in Theorems 4.1 and 5.2 of v0.2. Scaling one arm to create a shared eigenvalue supplies a failing realization at each remaining allowable interior position. Combining this with Koljančić and Oblak's Theorems 5.5 and 5.7(B) gives the three-way classification. Ma and Zhang, v2, Theorem 1 and Corollaries 5–6, give integer allowance witnesses, a unit-edge criterion and selected three-way subfamilies.

## Definitions and assumptions

    $n$ is a positive integer and $1\le k\le n$. All entries of both matrices are real. The support of $A$ includes both orientations of every path edge and exactly one diagonal position.
