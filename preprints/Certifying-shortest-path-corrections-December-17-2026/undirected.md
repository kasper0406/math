# Can regions certify a return before their gates have prices?

[Limits of one partition](partition.md) · [Code](checks/iris_offset.py) · [Exterior calculations](checks/iris_zone.py) · [Replay](README.md)

**Yes, under checkable conditions.** For connected undirected graphs with nonnegative costs, the passes below take deterministic $O(m+n)$ work and space. They certify strictly slack directions using only comparison and addition on costs. The remaining graph is directed. All original shortest paths survive. There is no bound here on the cost of solving that graph.

## A test for a return to the anchor

Pick connected parts $A$ and one anchor $r$ in each selected part. Omit the source part. For every exterior vertex $q$ touching $A$, let $R(q)$ be the cost of **any** walk from $q$ to $r$. On $A$ with $r$ removed, find labels $h$ satisfying

$$
 h(y)+R(q)\le w(q,y)\quad(q\notin A,\ y\in A\setminus\{r\}),\qquad
 h(v)\le h(u)+w(u,v)
$$

on every remaining internal direction $u\to v$. Only components with an exterior contact require labels. Remove a positive direction $x\to r$ when $x$ is labeled and $h(x)+w(x,r)>0$.

**Proof.** A shortest path to $x$ already visiting $r$ cannot return tightly on a positive edge. Otherwise take its last entry $q\to y$ into the part. The suffix stays away from $r$. Adding the inequalities along it gives $d(x)\ge d(q)+R(q)+h(x)\ge d(r)+h(x)$. The strict test suffices. No comparison of upstream gate distances is required. Zero returns are left alone by this rule. Other tests may still prove them strictly slack.

**Construction.** Start each $R(q)$ with the cheapest route through any contact and the part tree to $r$. Also try a walk through the exterior owned by $A$, ending with an edge into $r$. Scan that exterior for neighbors of direct contacts to $r$ and propagate toward larger hop levels, keeping the cheapest candidates at each level. This reads each owned row constantly often and never scans a shared gate on behalf of every adjacent part. Take the smaller available walk bound.

Seed $h$ by the minimum contact differences $w(q,y)-R(q)$, then propagate them once along increasing unweighted distance from those seeds inside $A$ without $r$. Check every internal inequality. If any fails, skip this additional test in that part. A candidate propagated through only some routes could otherwise be too high. Represent $a-b$ by $(a,b)$ throughout. Compare two such pairs by comparing $a+d$ with $c+b$ for the second pair $(c,d)$. Negative weights or subtraction operations are unnecessary.

## A case where distant gates cancel

Use the [two-hub graph](partition.md) with $P=1$ and $H_i$ distinct powers of 64. Write $x$ for the anchor, $t$ for the other hub, $B=64^{k+1}$ and $g$ for a gate with $gx$ of price $B$. Each $xy_i$ costs $H_i$, each $y_i z_i$ costs one, and $t$ touches both private sites at $B/2$. Replace $gt$ with $h$ two-site layers. From $g$ through the last layer take $h$ steps of price $B/(4h)$, with every link between consecutive layers present. The last links into $t$ cost $3B/4$. The pair in each layer has a unit link. The formulas specify inputs.

Couple two such ladders with one extra edge at equal depth. Their gates can have independent upstream prices. If an optimal route into $x$ ends with a reverse spoke, it must previously enter through some last-layer vertex $v$ and $t$. From $v$ that costs at least $3B/4+B/2+H_i$. Going backward to $g$ and then directly into $x$ costs at most $B/4+B$. The strict improvement is independent of the upstream path. In the automatic interior test this gives $h(t)\ge -B/2$ and $h(y_i)\ge0$. The equal-cost ladder realizes these values. The proof only needs the return walks within the owned ladder and the listed contacts into the hub region.

In a different control with a direct $gt$ of price $B$ and a direct $gx$ of price $4B$, exactly the smallest reverse spoke is tight. Even here exposing $t$ as a singleton and applying the shared-contact test below removes the other 63 of 64. This is a separate partition obtained by simultaneously cutting off tree leaves with input degree at least four.

## Choosing parts and treating a common entrance

* **Initial parts.** The plain trial joins each vertex to its lightest neighbor, then each resulting component to its lightest external neighbor. The delayed corridor can join the target from outside. In the guarded version first join all links simultaneously cheapest at both endpoints, taking a spanning forest on ties. In the second round let a nonsource component choose its cheapest outgoing link of cost $w$ only if $w>2D$, where $D$ is the total cost of its first tree. A shared order on cost and endpoints prevents a cycle of distinct choices, since the outgoing choice at each successive component is at most the preceding candidate. Deduplicate mutual choices and equivalent parallel edges. A constant number of scans and traversals suffice. This rule is a heuristic for selecting useful parts.
* **Baseline.** For a part write $b=\min_{v\in A}d(v)$. Put $\ell(x)=0$ on every boundary vertex and on the source, and use the minimum incident price elsewhere. Then $d(x)\ge b+\ell(x)$. An internal direction $x\to y$ is slack if $\ell(x)+w(x,y)>F(y)$ and $d(y)\le b+F(y)$. The [baseline test](partition.md) used the greatest tree distance from a possible first entry. It cannot remove a single reverse spoke on the direct two-hub example for **any** partition and tree.
* **Shared contact.** For each exterior tail $q$, let $m(q)$ be its cheapest edge into the part. If $q$ is the last exterior vertex on a path achieving $b$, then $d(q)+m(q)=b$. Thus any one cheapest head suffices as candidate. Ignore $q$ if $m(q)$ exceeds the least known walk upper bound in the part. For one remaining tail with the most incident contacts compute $\min_v(w(q,v)+d_T(v,y))$ at every $y$ with two tree sweeps. Subtract $m(q)$ symbolically. For all other tails together use the maximum distance from one cheapest head per tail, again in two tree sweeps. Take the larger bound. A source part may use the source alone. All boundary vertices retain $\ell=0$.
* **Predecessor.** Choose a path to the part minimizing cost and then hop count. For $q\ne s$, if every exterior neighbor $p$ of $q$ has $m(p)\le w(p,q)+m(q)$, then $q$ cannot be the final exterior vertex of that path. The actual predecessor would give a no-costlier walk with fewer hops. This removes a candidate only. To avoid quadratic repeated scans, each $q$ pays for this test in at most one adjacent part, chosen by its cheapest crossing link. Per-part arrays indexed by exterior endpoint are cleared only on touched rows.

## Bounds from a larger exterior

A gate is a vertex outside $A\cup Z$ with a link into it. The exterior $Z$ never includes the source. Pick a shortest path attaining $b$ and its last gate $p$. For any lower bound $L(p)$ on its remaining cost to the part and any walk bound $R(p)$ from $p$ to $r$,

$$
 d(r)\le b+\max_p(R(p)-L(p)).
$$

Add the tree distance from $r$ to $y$ to obtain $F(y)$. This bound can be used alongside the shared-contact test, with removal justified by either. There are two ways to pay for $Z$.

1. For each part grow an unweighted search from its vertices. Keep exterior neighbors of its anchor fixed outside the search. Charge admitted rows by full degree against twice the volume of the part. Overlaps are allowed. The sum of budgets is linear.
2. Select nonsource parts whose boundary vertex of largest tree degree has degree at least four, using that vertex as anchor. Treat all other parts as potential exterior. Freeze the source and all still-free neighbors of selected anchors. Run one simultaneous unweighted search from selected parts into free vertices. First discovery assigns each vertex to at most one part. This gives linear total volume even for arbitrarily long approaches. Protecting every nonsingleton part would block the ladder search.

For a fixed zone, recompute hop layers from $A$ inside $A\cup Z$. Any gate walk upper bound suffices, so use decreasing-layer routes ending with tree travel to $r$. For lower bounds set the entire part to zero. At each exterior vertex offer three possible labels, in descending order.

* Minimum path price to the part using only strictly decreasing layers.
* Minimum with at most one step failing to decrease. Scan in layer order, using the first values after a nondecreasing step.
* Sum through the current layer of the cheapest price across each consecutive layer cut.

The last labels satisfy both edge inequalities, since any edge changes layer by at most one. They bound the other two labels from below. Begin with the first choice. If $h(v)>h(u)+w$, reduce $h(v)$ to its highest available choice satisfying this constraint and queue its row again. Each row is scanned at most three times in this repair. Every forced reduction is necessary for any feasible selection still bounded by current labels. The last choice always suffices against the current neighbor. This yields the greatest feasible labeling from the three choices. For each gate use $L(p)=\min_z(w(p,z)+h(z))$ over neighbors inside the search. Summing the inequalities proves validity along any final suffix. The plain layer sum alone can combine mutually incompatible cheap portions of different tracks.

## Sharing a lower bound and coupling gates

In the ownership version, take connected components $W$ of the selected parts and all owned exterior vertices together. In a component give each selected part $A_i$ a proposed offset $p_i$, the least direct gate price to its anchor or zero if none. Set $h=-p_i$ throughout $A_i$. Propagate from all selected parts by increasing hop distance, minimizing the proposed values plus edge prices. Use the result only if every internal inequality $h(u)\le w(u,v)+h(v)$ holds. For a gate let $L(g)=\min_{v\in W}(w(g,v)+h(v))$ over actual contacts. The last gate on an optimal route into $A_i$ gives

$$
 b_i\ge d(g)+L(g)+p_i.
$$

This holds even if the suffix crosses other parts. If every gate touches $r_i$, take the maximum of $w(g,r_i)-L(g)-p_i$ using cheapest direct links. This bounds $d(r_i)-b_i$.

For a second option take a single global breadth-first spanning forest outside the union of **all** selected parts and their owned vertices. Start each relevant component $K$ at an incident gate $q_K$. Let $D(g)$ be the tree distance to that pivot. Both directions are valid walks. For each $W$ group its gates by $K$, using

$$
 L_K=\min_{g\in K}(L(g)-D(g)),\qquad
 R_{iK}=\min_{g\in K,\ g\sim r_i}(D(g)+w(g,r_i)).
$$

Only gates touching $W$ participate. If $R_{iK}$ exists for each group, the largest $R_{iK}-p_i-L_K$ is a valid gap. Indeed the true group supplies $b_i\ge d(q_K)+L_K+p_i$ and $d(r_i)\le d(q_K)+R_{iK}$. The tree may give a very weak gap when the gates are far apart. Neither option needs all pairs of gates and parts. Visit actual contacts in arrays, count distinct groups reached, and aggregate only when that count is complete. A gate incident to several pieces occurs in at most its number of crossing links. Every stage uses a constant number of row scans over disjoint regions, charged volumes, or lists of contacts. Signed expressions use pairs of sums.

## What remains open

The [replay](checks/iris.txt) distinguishes these tests. The last one, `avoid`, adds the conditional return test to the version with shared exterior ownership and both joint bounds. The separately budgeted local search can do better elsewhere. Any constant number of simultaneous filters can be combined on the original symmetric input.

A two-level control still leaves a large strong component. Take the second graph in [the partition obstruction](partition.md), call the parent of the whole graph $x$, and add a new source with links to $x$ and one last child of prices $B$ and $4B$ above all internal prices. In the first round, private pair links join and $x$ stays alone. Each parent chooses a child pair and each child chooses its parent. The source cannot send in the second round. The only possible merger of $x$ with a module is through the one parent it chooses. Hence at least $2(k-1)$ reverse links into $x$ cross parts and survive with their forward directions. For 64 parents of eight child pairs each the tests retained 126 of 128 in the same strong component as $x$. This is a failure of these specific choices. The true downward distances in this family are easy.

The next useful question is how to apply the conditional return proof to **contacts crossing parts**, e.g. by treating all arms incident to a common anchor together without copying the interior of a neighboring region for each anchor. An unrestricted upper bound still needs a linear total charge for discovery and all residual solves. No recursive cost estimate, directed extension, or general lower bound follows from the present results.
