# Exact tree preparation with coherent allocations

A second application of [Tree prices and coherent routing](paper.pdf). This is a proposed resource model. Classical communication and local computation are free. The coherence across allocations is part of the supplied resource. We count the label explicitly and also give a version with a subexponential label alphabet. All logarithms are natural.

See the [rate at prescribed exponential infidelity](smoothing.md) for the corresponding approximate preparation problem on trees with one central edge and attached leaves.

## Resource and result

On a finite weighted tree with at least two vertices put $W=\sum_e a_e$, $\delta=\lambda/2>0$. All vertices are parties, including intermediate vertices with trivial target spaces. Given a probability law $p_j>0$ on finitely many labels and integers $r_{ej}\ge1$, supply the normalized pure state
$$
 \Omega=\sum_j \sqrt{p_j}\,|j\rangle^{\otimes |V|}
             \otimes\bigotimes_e \Phi_{r_{ej}},
 \qquad \Phi_r=r^{-1/2}\sum_{i=1}^{r}|i,i\rangle .
$$
Each pair lives on the endpoints of its edge. Registers of different sizes are embedded in common finite-dimensional spaces. Let $s_j=\sum_e a_e\log r_{ej}$. Give the common allocation label a real length $\ell_j$ subject to Kraft's inequality $\sum_j e^{-\ell_j}\le1$. Charge the weighted length on every edge. Define
$$
 C(\Omega,\ell)=\delta\log\sum_j p_j\exp((s_j+W\ell_j)/\delta).
$$
For a unit pure target $X$, let $C_n(X)$ be the infimum of this cost over such resources and lengths allowing exact deterministic finite-round LOCC preparation of $X^{\boxtimes n}$. The protocol may depend on the target. No extra shared entangled state is allowed.

**Theorem.** For every $n\ge1$,
$$
 \boxed{\quad nP(X)\le C_n(X)\le nP(X)+[D+(W+\delta)L]\log(n+1).\quad}
$$
Here $P$ is the single-copy Schatten minimum in the paper, $d_e$ the smaller of the two product dimensions across edge $e$, $D=\sum_e a_e\binom{d_e}{2}$ and $L=\sum_e(d_e-1)$. The same bounds hold for binary prefix codes. The decoder can use the actual edge ranks of each joint sector. In particular $C_n(X)/n\to P(X)$. On a four-qubit unit path at $\lambda=1/2$ the coefficient of $\log(n+1)$ is $97/4$.

## Converse and code lengths

Put $b=W+\delta$, $w_j=p_j^{\delta/b}\exp(s_j/b)$ and $z_j=e^{-\ell_j}$. The sum inside the logarithm is $\sum_j z_j(w_j/z_j)^{b/\delta}$. By convexity it is at least $(\sum_j w_j)^{b/\delta}$, attained by $z_j=w_j/\sum_k w_k$. The result after taking $\delta\log$ is exactly $P(\Omega)$ by the labelled direct-sum law, scalar covariance and the Bell-pair values in the paper. Rounding the optimal lengths up to multiples of $\log 2$ would cost less than $W\log 2$ extra by Kraft's theorem. For the upper bound we can avoid even that penalty.

The instrument inequality of the paper gives $\sum_i N(M_i\Omega)^2\le N(\Omega)^2$ for the refined product Kraus outcomes of any such LOCC protocol. If the output is a fixed pure state, each nonzero vector is proportional to it. Local discarded systems can be measured in product bases to refine the branches, since the reduced output has rank one. Thus $P(\Omega)\ge P(X^{\boxtimes n})=nP(X)$.

The converse needs only a finite product Kraus decomposition of the channel. Indeed even with general measurement alphabets the normalized Choi state of a finite-dimensional LOCC channel is separable across the parties. It is the output on local maximally entangled test pairs, and averaging post-measurement product states preserves separability by compactness. By Carathéodory it is a finite mixture of pure product states. Vectorizing back gives the required product Kraus representation, which need not be the original transcript. Compare [Chitambar et al.](https://arxiv.org/pdf/1210.4583#page=8).

## A coherent decoder

Choose a root so that each descendant side has physical dimension at most that of its complement. Such a vertex is a weighted centroid for vertex masses $\log\dim H_v$. Starting at any vertex, move into a component containing more than half the total mass as long as one exists. No edge is traversed twice. If all masses vanish, any root works.

Use the joint Schur decomposition $X^{\otimes n}=\sum_\mu X_\mu$ in the paper, with all zero sectors omitted. Take $p_\mu=\|X_\mu\|_2^2$. For the edge with descendant set $S_e$, define
$$
 D_{e,k}=\operatorname{im}\Pi^{S_e}_{k}\subseteq
       (\bigotimes_{v\in S_e}H_v)^{\otimes n},\qquad
 r_{e\mu}=\dim D_{e,\mu_e}.
$$
Crucially we use the whole isotypic space. Its size may exceed the actual sector rank, but the space and chosen compression depend **only** on the one edge label $\mu_e$. Its extra cost fits the polynomial factor in the theorem.

**1. Distribute copies of the edge labels.** Each vertex initially has the full label $\mu$. It coherently copies the basis value $\mu_e$ into one register for each incident edge by a reversible controlled addition. Eliminate all copies of the full label except the root's by measuring them individually in a Fourier basis and sending the outcomes to the root for phase correction. For a register of size $m$ the bra on label $j$ contributes a known phase times $1/\sqrt m$. The root still has that value in an orthogonal register and can cancel the phase. Each outcome is uniform, regardless of the allocation. This procedure never measures the underlying allocation in its defining basis.

**2. Prepare before sending.** Conditional on its full label $\mu$, the root prepares the entire normalized vector $X_\mu/\sqrt{p_\mu}$ locally, including registers intended for the other parties. It can erase its own full label by controlled subtraction using the orthogonal joint sector subspaces of these registers. The edge labels and Bell pairs are untouched. All these operations are local isometries on the indicated subspaces, extendible to physical operations on the full finite registers.

**3. Send a subtree.** Proceed from the root downwards. At edge $e$ the parent holds the whole physical target subsystem for $S_e$, supported in $D_{e,k}$ when the two remaining edge registers have value $k$. Compress it by a fixed isometry from $D_{e,k}$ to $\mathbb C^{r_k}$ with $r_k=\dim D_{e,k}$. Teleport conditional on the two copies of $k$ using its allocated pair, then undo this compression at the child. No other edge label is needed for this operation. The following construction ensures coherence between different dimensions.

Choose a common integer $M$ divisible by every $r_k^2$ for this edge. For each $k$ fix a map $f_k$ from $M$ outcomes onto the $r_k^2$ Bell outcomes with equal fiber sizes. For common outcome $t$ use one Kraus operator at the sender, block diagonal in $k$, whose block on the compressed register and sending half of the pair is
$$
       (r_k/\sqrt M)\langle \operatorname{Bell}^{(k)}_{f_k(t)} | .
$$
Retain the sender's edge label as an orthogonal output. The operators sum to a complete measurement in the sense $\sum_t K_t^*K_t=I$ on the promised subspace by equal fiber sizes, and can be completed outside it. Correct the receiver's byproduct using $k,t$, including any phase. For each $t$ the resulting map on **every** label block is the identity transfer with the same amplitude $1/\sqrt M$, also for states entangled with the rest of the system. The physical transfer leaves no local outcome other than $t$ or discarded record of $k$. A measurement that first sampled the dimension-specific result and retained it privately would not justify this step.

**4. Erase that edge label.** Fourier-measure the sender's remaining edge register and correct the phase using the child's copy. The child now holds the full decompressed subtree. Erase its copy by a controlled subtraction on the orthogonal spaces $D_{e,k}$. Each component of the superposition has been transferred identically, preserving all deeper sector promises. Sibling transfers act on disjoint physical subsystems. Induction therefore sends all registers and erases all labels exactly. The net map for any complete transcript yields a common scalar times $\sum_\mu X_\mu$. The protocol can use very large classical alphabets and local memory. This is an existence result without an efficiency claim.

## Refinement using the actual sector ranks

One can take $r_{e\mu}=\operatorname{rank}_e X_\mu$ on **every** edge simultaneously. The elementary decoder above is sufficient for the cost theorem. This stronger statement matters if the multiplicity spaces have much smaller support than their ambient dimensions. Simply substituting the ranks there could require access to the full label after erasing it.

Root the tree arbitrarily and let $G=S_n$ act on $K_v=H_v^{\otimes n}$ by permutation. For a fixed tuple $\mu$, put the irreducible unitary representation $V_e$ of shape $\mu_e$ on each edge, of dimension $f_e$. At the root use a trivial one-dimensional incoming representation. Define the local space
$$
 M_v=\operatorname{Hom}_G\left(V_{\rm in},K_v\otimes\bigotimes_{e\text{ out}}V_e\right).
$$
Give it the inner product specified by $T^*U=\langle T,U\rangle I$ by Schur's lemma. Evaluation $M_v\otimes V_{\rm in}\to K_v\otimes\bigotimes_{e\text{ out}}V_e$ is isometric onto the appropriate isotypic subspace. Given the outgoing shapes, the ranges for distinct incoming shapes are orthogonal. All maps depend only on the incident labels. Fix common bases and pad registers by zeros as needed.

Top-down evaluation from the root defines an isometry $J_\mu$ on $\bigotimes_v M_v$. Its range is precisely the invariant subspace with the specified descendant shapes. Indeed at each leaf resolve $K_v$ into isotypic spaces and pull the multiplicity factor outside the group action. Repeat at its parent on the remaining physical and outgoing representation factors. At the root retain the trivial type. This bottom-up decomposition is inverse to evaluation. Write $Y_\mu=X_\mu/\sqrt{p_\mu}=J_\mu Z_\mu$.

**Rank identity.** At any edge $e$,
$$
 \operatorname{rank}_e Y_\mu=f_e\operatorname{rank}_e Z_\mu .
$$
Stop evaluation just before entering the descendant subtree. On the outside multiplicity factors it gives an isometry into the outside physical space tensored with $V_e$, with image invariant under the simultaneous group action (each vector is fixed). On a basis vector $i$ write the image as $\sum_h u_{ih}\otimes |h\rangle$. Tracing the outer product of images $i,j$ over outside physical factors gives a matrix commuting with $G$ on $V_e$, of trace $\delta_{ij}$. Thus $\langle u_{ih},u_{jk}\rangle=\delta_{ij}\delta_{hk}/f_e$. On the inside, evaluation sends basis vectors $l$ of the descendant multiplicities and $|h\rangle$ to an orthonormal family. The flattening in these orthonormal coordinates is the flattening of $Z_\mu$ tensored with $I_{f_e}/\sqrt{f_e}$, proving the identity.

**Decoder.** Keep full labels initially and split each supplied pair by a controlled reindexing into pairs of dimensions $\operatorname{rank}_e Z_\mu$ and $f_e$. Using the first pairs, prepare $Z_\mu$ distributed across the vertices. The root prepares the vector locally and sends each subtree down, compressed to its actual support as in step 3. Here all parties still know $\mu$, so the compression can depend on the complete tuple. Use the common transcript construction at each edge, retaining full labels throughout.

Keep a copy of each incident shape at both endpoints. Eliminate all full labels, including the root's, one coordinate at a time by Fourier measurement with phase correction at an endpoint retaining that coordinate. The full label may be represented as a tuple in a product alphabet even if only some tuples occur. The remaining pairs have sizes depending only on the corresponding edge shape. The root now applies its local evaluation. Send each outgoing representation register using the remaining pair, with the common transcript of step 3, then erase the sender's edge label by Fourier measurement corrected by the receiver. On receiving its input the child evaluates locally. It can erase its incoming label by the orthogonality of the evaluation ranges for fixed outgoing shapes, controlled by the still available outgoing labels. Proceed down the tree. Each complete corrected transcript has the same amplitude on every allocation, and the final vector after normalization is exactly $\sum_\mu\sqrt{p_\mu}J_\mu Z_\mu$.

This argument uses classical representation theory of symmetric tensor networks. Compare [Singh, Pfeifer and Vidal](https://arxiv.org/abs/0907.2994) and [Singh and Vidal on minimal symmetric tree bonds](https://arxiv.org/abs/1307.1522). The extra protocol step is to distribute the multiplicities while the entire shape tuple is still available and transmit the irreducible registers afterwards.

## Cost and interpretation

The rank count of Theorem 1 in the paper gives
$s_\mu\le n h_\mu+D\log(n+1)$.
Also $\delta\log p_\mu+n h_\mu\le nP(X)$ by the exact lower sector estimate. Thus each $w_\mu$ is bounded by $\exp((nP(X)+D\log(n+1))/b)$ and there are at most $(n+1)^L$ sectors. Optimization of the real lengths proves the upper bound.

**Sharper finite-copy comparison.** The pointwise estimate before replacing the maximum by $P$ reads $\delta\log p_\mu+n h_\mu\le nB_n(X)$. Using it above and applying the converse gives
$$
 0\le P(X)-B_n(X)\le [D+(W+\delta)L]\frac{\log(n+1)}{n}.
$$
Homogeneity extends this to all nonzero inputs. This improves the constant in Theorem 1 when some $a_e<\delta$ and $L>0$. There is no circular dependence. The main paper first proves its weaker bound by ordinary sums, then proves the instrument inequality used here.

**Binary codes.** For each shape, record its second and later row lengths padded to $d_e$ total rows. The first is determined by $n$. Each recorded number belongs to $[0,\lfloor n/2\rfloor]$, so $k=\lfloor\log_2 n\rfloor$ bits suffice, even for $n=1$. The fixed-length code uses $Lk$ bits and gives at most $2^{Lk}$ summands in the cost. The same pointwise estimates give an overhead at most $D\log(n+1)+(W+\delta)Lk\log2$.

**A formulation without a prefix convention.** If the label alphabet size $m_n$ is subexponential in $n$, omit the length charge and use $C^0=\delta\log\sum_jp_j e^{s_j/\delta}$. The converse with uniform lengths gives $C^0\ge nP(X)-W\log m_n$. The same decoder uses polynomially many labels and $C^0\le nP(X)+(D+\delta L)\log(n+1)$. Consequently the infimum asymptotic cost per copy over such sequences is exactly $P(X)$. Without a size restriction or charge, the coherent flags could supply unpriced entanglement.

For a nonflat Schmidt law $p$ of rank two on a single edge of length one, $P(X)=(1+\delta)\log\sum_i p_i^{\delta/(1+\delta)}<\log2$. A fixed-rank exact Bell supply needs $\log2$ per copy. This difference is a change in the resource model. The coherent resource is given as a state and the exponential cost is a specified accounting rule, not a way to beat a fixed-rank converse using the same inputs.

**A same-model benchmark.** On the unit four-site path at $\lambda=1/2$, put $R_j=\prod_e r_{ej}$. Across $AC|BD$ the resource has Schmidt probabilities $p_j/R_j$ repeated $R_j$ times. By [Nielsen's majorization criterion](https://arxiv.org/abs/quant-ph/9811053) and Rényi monotonicity,
$$
 nH_{1/5}(X_{AC})\le \tfrac54\log\sum_j p_j^{1/5}R_j^{4/5}
 \le \tfrac{13}4\log\sum_j p_j^{1/13}R_j^{4/13}=P(\Omega).
$$
Here $X_{AC}$ denotes the reduction, $H_\alpha$ is Rényi entropy in nats, and the second inequality uses the power sum of order $13/5$. The fixed allocation strategy gives $C_n\le n\sum_e\log\operatorname{rank}_e X$. The rate theorem closes the interval in this model. For example take $X=\sum_{i=1}^3\sqrt{p_i}|iiii\rangle$ with probabilities proportional to $(2^{13},1,1)$. The exact cost is $3nH_{1/13}(p)$, strictly between the two elementary bounds. Use the label as the output, all pair ranks one, and concatenate the optimal prefix words 0, 10 and 11. The converse follows by the direct-sum law. This example uses exponentially many labels and pays for them.

## Context

[Yamasaki, Soeda and Murao, Theorem 5](https://arxiv.org/pdf/1705.00006#page=6) determine exact edge costs on a tree for fixed Bell dimensions. [Harrow, §§1–2 and Lemma 2](https://arxiv.org/pdf/0909.1557) explains the importance of clean protocols in superposition. [Bellomo et al., Theorem 6](https://arxiv.org/pdf/1710.01513#page=6) connect exponential coding penalties to Rényi entropy in source compression. Here the exact decoder uses the commuting Schur decomposition to choose correlated edge allocations under the stated coherent supply convention. This note makes no priority claim.

[Yamasaki and Murao, Lemma 4 and Theorem 7](https://arxiv.org/pdf/1807.11483) treat reference-preserving splitting and encoding with fixed resources. [Miguel-Ramiro, Pirker and Dür](https://arxiv.org/abs/2005.00020) discuss coherent network tasks and removing distributed controls. The local orthogonal ranges used here make the final label erasures possible.
