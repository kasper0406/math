# Certifying batches of corrections without ordering independent arrivals

[Solver](checks/kite_wave.py) · [Limits of explicit maintenance](maintenance.md) · [Sorting example](sorting.md) · [Replay](README.md)

## Result and scope

For directed nonnegative real arcs, let $M=m+n$. A deterministic comparison-and-addition solver returns exact indexed distances in

$$
 O(M+P\log(2+n))
$$

time and $O(M)$ space. Here $P$ is the total number of sites still **wrong** at the start of the final heap repairs, counted on disjoint pieces. The solver needs no knowledge of the answers or $P$. The bound includes all discovery and revalidation work for a fixed volume allowance. In particular it is linear if $P=O(M/\log(2+n))$. This parameter is a sufficient condition. It can be linear in $n$ on a sparse graph, and the [last section of the chain proof](sorting.md#what-happens-after-the-extra-cheap-link-pass) shows that the default program can actually sort.

The following test certifies how much of a correction can survive outside the area where it arose. A single sweep handles arbitrarily many independent corrections separated by sufficiently costly multi-edge routes. The reduction can turn one large strongly connected graph into an acyclic one before any price queue is needed. It also works when some corrections escape, with a weaker bound.

The program accepts one source or optional starting prices, which may be signed. Omit unreachable vertices during solving and lift their output to infinity. Give both orientations for undirected graphs. Every numerical difference in the discussion is stored as a pair of ordinary sums $a-b$. To compare with $c-d$, compare $a+d$ with $c+b$. Only the graph data and counters use integer operations. Measurements, input generators and independent tests are outside the cost model.

## A maximal certificate for fixed labels

Let $U$ lie between true distances $d$ and the supplied starts. The initial choice is a cheapest walk among minimum-hop walks from the start set, including the starting price in the cost. Replacing the starts by $U$ preserves $d$, since $d$ is feasible below $U$ and $U$ is below the original starts. Let $L\le d$ be any pointwise lower bound.

A set $S$ can be settled together if every edge into it satisfies

$$
 U(v)\le
 \begin{cases}
 U(u)+w,&u\in S,\\
 L(u)+w,&u\notin S.
 \end{cases}
$$

Take the last entrance into $S$ along an optimal walk, or start within $S$ if it never leaves. Following the inequalities proves $U(v)\le d(v)$ on $S$. To find the largest such set, mark every head with $U(u)+w<U(v)$. Search forward from the marks along arcs with $L(u)+w<U(v)$. No marked head can be certified, and exclusion propagates along the search arcs. The complement passes the tests. This is maximal for the displayed certificate, which can miss exact sites.

An individually rejected arc satisfying $L(u)+w\ge U(v)$ remains rejected as $L$ rises and $U$ falls. This alone gives no cost bound for maintaining reachability after every change. The [adversarial reduction](maintenance.md) embeds arbitrary directed edge deletions in perfectly valid lower-label updates. The program takes snapshots and budgets their combined size. The fixed-label reasoning is closely related to our [earlier screening method](../Screening-and-batching-shortest-path-corrections-December-15-2026/). The new question is how to obtain effective lower bounds across competing corrections.

## Charging each improvement once

Freeze $U$ for the current phase. Define

$$
 A_v=\min(U_v,\min_{u\to v}(U_u+w)),\quad
 \gamma_v=U_v-A_v,\quad
 g_{uv}=U_v-U_u-w,\qquad s_{uv}=\max(0,-g_{uv}).
$$

A root is a vertex with $\gamma_v>0$. With no roots return $U$. Otherwise let $\beta$ be the smallest $A$ at a root. Start from any vertex whose price is exact and take a simple optimal suffix on which every subsequent head strictly improves over $U$. Such a suffix exists for every wrong vertex by starting at the last exact site of a shortest walk with synthetic starts $U$. Its first step has positive gain, reaches a root and gives a price at least $\beta$. All later steps $x\to y$ satisfy $U_x>\beta$ and $\beta+w<U_y$ by nonnegativity and strict improvement. Use precisely those candidate arcs for the following search. Every wrong vertex is reached.

Run simultaneous forward unweighted breadth-first search from the roots. Assign each reached site $x$ to its first root $r(x)$ and record hop level $j(x)$. A territory consists of one root and all its assigned vertices. Build nonnegative labels $a_x$ within each territory, zero at its root, with

$$
 a_y\le a_x+s_{xy}
$$

for every internal search arc. They lower-bound accumulated slack from the root within that territory. For root $r$ define its possible **escape amount** and each site's local contribution by

$$
 \lambda_r=\max\bigl(\{0\}\cup
 \{\gamma_r-a_x-s_{xy}: r(x)=r,\ r(y)\ne r\}\bigr),\quad
 b_x=\max(0,\gamma_{r(x)}-a_x-\lambda_{r(x)}).
$$

Write $F=\sum_r\lambda_r$. A uniform sum of all initial gains would charge every other territory even when a correction cannot leave it. Here only the escape amounts accumulate. At a root $\lambda_r+b_r=\gamma_r$. Along an internal arc $b_x\le b_y+s_{xy}$. On an exit $b_x\le s_{xy}$. The cap at every reached site is

$$
 U_x-d_x\le F+b_x.
$$

**Proof.** Follow the simple suffix. Let $T$ contain just the heads of positive-gain steps taken so far. The accumulated gain through $x$ is at most

$$
 \sum_{r\in T}\lambda_r+
 \begin{cases}
 b_x,&r(x)\in T,\\
 0,&r(x)\notin T.
 \end{cases}
$$

The first step earns at most $\gamma_r$ at its head $r$. A nonpositive step pays its slack. Within a territory the bonus inequality passes the bound to the next site. On an exit the whole possible bonus is absorbed. A positive step into $y$ introduces a fresh root because the path is simple. If the preceding site also belongs to $y$'s territory, the previous bonus is absent because $y$ is fresh. Otherwise it is zero since the exit has slack zero. Add at most $\lambda_y+b_y$. This proves the invariant. The gain telescopes to the actual correction. Exact sites satisfy the cap trivially.

**A stronger last step.** If the next head $y$ is a root, take a simple optimal path ending in $x\to y$. Its prefix to $x$ cannot already have used $y$. Its correction bound is $F-\lambda_y$, plus $b_x$ only if $r(x)\ne y$. For a nonroot head use $F+b_x$. Denote this bound by $D_{xy}$. A direction can be omitted from strict repair whenever

$$
 U_x+w-A_y\ge D_{xy}.
$$

It cannot be the last step of a simple optimal suffix into $y$ beating $A_y$. Use $L_x=\max(\min(U_x,\beta),U_x-F-b_x)$ at reached sites and $U_x$ elsewhere. Also omit edges with $L_x+w\ge A_y$. Solve with starts $A$ on the retained arcs. A shortest path to each improved site can restart after its last exact $A$-site. All remaining steps beat $A$ and survive by the prefix proof on the original optimal path. Any omitted initial step out of an exact $U$-site is already covered by $A$. The new optimum is exactly $d$. This argument concerns indexed distances. It does not assert preservation of every shortest path.

## Obtaining the labels in linear work

Within a territory, a hop level increases by at most one per edge. A first choice at level $j$ is the sum of the least slacks crossing the successive layer cuts up to $j$. Every path pays those cuts. These labels satisfy the internal inequalities. Arbitrarily long territories cost one pass over their lists of cuts.

For a sharper choice, first compute the cheapest slack route from the root along strictly increasing levels. Then allow one exceptional step, by relaxing the first values on all internal arcs into a second array and sweeping increasing levels again. Each site now has three options in descending order, ending with the cut sum. Begin at the largest. Whenever $a_y>a_x+s$, lower $a_y$ to its greatest option satisfying this constraint and queue its row. The cut sums always remain possible, since the current tail label is at least its cut sum. A discarded choice was impossible in every feasible selection bounded by the previous labels. The queue visits each row at most three times. This adapts the [exterior calculation](undirected.md) to directed slack within a territory.

The special case $F=0$ has a useful consequence. Crossing arcs cannot carry any strict improvement beyond the starts $A$, since $b_x\le s_{xy}$ on an exit, and a positive-gain crossing has $b_x=0$. All remaining repairs are independent by territory. The program checks this condition without pairwise tests between roots. Even unbounded territory depth is allowed. A cyclic interior may still require an additional solve.

## Scheduling and the cost of the remainder

Apply the maximal certificate to the reduced graph with upper prices $A$ and the new pointwise lower labels. Pass the best offers from certified vertices to blocked heads. An arc into a certified site can be ignored from now on because its price is already final. Process strongly connected components of the remaining dependency graph in topological order. Each receives the final offers of every earlier component before any local work. No comparison ranks independent components by price.

For each nonsingleton component the program tries the following linear schedule. Every tentative relaxation uses an actual arc and is safe even when the schedule misses an optimal path.

1. Begin with all sites attaining the least current start **within this component**. Keep the current and previous fronts available for three scans of their outgoing rows. Admit a still unseen neighbor to the next front if an offer from those rows now ties or beats its tentative price. A site participates in at most two windows.
2. Compare tentative prices on adjacent endpoints only, breaking ties by ID. Orient those comparisons from the smaller key to the larger and take a topological extension in linear time. Relax the original directed rows in that order. This [local order](checks/support.py) needs no comparisons across nonadjacent pairs.
3. In the default `fresh` version start again at the minimum inside the component. At each reached row try an arc if it is cheapest into its head or no dearer than the cheapest departure into a still unseen destination at the start of this row. If there are no unseen destinations, only cheapest arrivals qualify. Use each row at most once.
4. Queue all tails of current violations and propagate decreases, sending a newly touched row at most once in this pass. If any inequality remains violated, revalidate the component if credit remains. Otherwise use [strict heap repair](checks/merge_repair.py). No vertex is declared final merely because a schedule has passed it.

A phase costs a constant times its number of vertices plus arcs. For each recursive call charge that size against a single allowance, six times the initial size by default. Also limit the depth to the bit length of the initial reachable vertex count, plus the outer phase. All temporary structures over all phases fit in $O(M)$ total space. No full-size arrays are allocated per small component. The component DAG, internal lists and visit maps are built from the current phase only.

The terminal calls act on disjoint pieces. Strict repair sends all current prices and uses a Fibonacci heap only for strict decreases. The first extraction is exact by following an optimal path to its first site still waiting for a correct send. That site has an offer at its true price, and later sites cannot cost less. The same argument applies after each extraction. A correct site never decreases. Every incorrect site must decrease and be extracted once. The total scan, insertion and decrease work is $O(M)$ and the extraction cost is $O(P\log(2+n))$. This proves the claimed bound for the complete deterministic solver.

## A family that separates the bounds

For $k$ directed cells in a ring let each have a chain of $h$ unit steps from its root to its tail. From that tail go to the next root at cost one. A source offers $B+(h-j)D$ at position $j$, with $D=4h+10$ and $B=100khD$. Include a cheap separate violation via a two-edge path of price two beating a spoke of four. This keeps the global floor low. Each ring root gains $hD-1$, while each forward edge has slack $D+1$. The last step into the next root has slack zero. Accumulated slack reaches $h(D+1)$ at the tail. Thus all escape amounts vanish. The cross edges are paid for by the initial simultaneous correction and disappear. Inside each territory the remaining dependencies are acyclic.

For the skew version add another $h$-step unit chain between each root and its tail. Give all new internal sites their root's initial price. The additional track has slack one until the last step, which pays $hD+1$. Mixing cut minima between tracks underestimates the price of reaching a tail. Both real chains pay the same total, and the increasing-level proposal is feasible on every internal edge. The repaired labels therefore separate these cells too. At $k=3,h=2048$ the largest blocked component shrank from 12,288 sites under plain cut sums to one under repaired labels. This holds for unbounded $h$ without a bound on the number of input scales. Each instance has an elementary solution if the chains are identified in advance. The calculation illustrates what the automatic test can certify.
