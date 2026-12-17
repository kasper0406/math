# What a single partition can certify

[Entrance and return tests](undirected.md) · [Baseline implementation](checks/iris_offset.py)

The [relative test](checks/iris_offset.py) fixes connected parts of a positive undirected graph. Put the source and all endpoints of external edges into the entry set of their part. Write $C$ for the least walk upper bound at any site of the part. Keep as candidates the source and every site incident to an external link of price at most $C$. Let $F(v)$ be the largest distance in a spanning tree of the part from any candidate to $v$. Let $\ell(v)$ be zero on entries and the cheapest incident cost elsewhere. Only an internal direction $u\to v$ with $\ell(u)+w(u,v)>F(v)$ may be removed. Every tight direction survives.

The following obstacles allow arbitrary connected parts, spanning trees and walk upper bounds. The choice of all three may depend on the weights. These are limits on that test. They give no lower bound for general indexed shortest paths.

## Two hubs force the same surviving edges for every partition

Take a source $s$, two sites $x,t$ joined to $s$ at price $B$ each, and $k\ge 2$ private pairs $y_i,z_i$. For each pair add

* $xy_i$ of price $H_i$,
* $y_i z_i$ of price $P$,
* $ty_i$ and $tz_i$ each of price $B/2$.

Use $P=1$, permute the levels $H_i=64^{\pi(i)}$ for $1\le\pi(i)\le k$, and use $B=64^{k+1}$. These formulas specify inputs. The algorithm does not have to exponentiate costs. This is a sparse simple biconnected graph. Deleting either hub leaves the other attached to every private pair. Deleting the source still leaves a path between the hubs through a pair. Deleting a private site leaves the other connected to $t$ and the hubs connected through $s$.

The two hub distances are $B$, and the private distances are $B+H_i$ and $B+H_i+P$. These values are attained through $x$ and satisfy all edge inequalities. Thus $x\to y_i\to z_i$ survives. Consider either reverse direction. Both of its endpoints must be in the same part for removal to be possible.

* If the part contains $s$, the source is a candidate and $F$ at either target is at least $B$. The threshold on the left of the removal test is at most $H_i+P$.
* Otherwise $C\ge B$ because every nonsource site has true distance at least $B$. If the part contains $t$, then $t$ is a candidate via $st$. Reaching the reverse target from $t$ in the tree costs at least $B/2$, still above $H_i+P$.
* If the part contains neither $s$ nor $t$, the tail is itself a candidate via its link from $t$. Its lower offset is zero. Its tree distance to the head is at least the edge weight, since each forward edge was tight and the original graph is symmetric. The strict test fails even in equality.

Consequently all $x\leftrightarrow y_i\leftrightarrow z_i$ survive in one strong component. This holds even for the union of deletions certified by arbitrarily many independent partitions on the **original** graph. A new filter that also uses the price of reaching the outside endpoint can eliminate the example's false candidates. For instance, reaching $t$ already costs $B$, so entering a private site from $t$ costs $3B/2$. This fact is lost by comparing $B/2$ alone with $C$.

## A conflict between two levels

There is a separate reason a single partition can miss many useful reverse directions. Take a source $x$ and $N$ pairs $y_i,y'_i$. Join $x$ to both members at price $H_i$. Each pair has $r$ child pairs $z_{ij},z'_{ij}$. Join both members of the parent to both members of each child at price $h_{ij}$. Give every pair an internal edge at price one. The $h_{ij}$ for each $i$ independently permute $64^1,\ldots,64^r$, and the $H_i$ permute $64^{r+1},\ldots,64^{r+N}$. The true distances on parent and child pairs are respectively $H_i$ and $H_i+h_{ij}$, as witnessed by the downward paths and the edge inequalities.

For each $i$ there are two cases.

1. Neither parent site belongs to the source part. Then both links back to the source cross the partition, so both directions of the two links stay.
2. At least one parent site $y$ belongs to the source part. All $2r$ downward directions from $y$ are tight. Each reverse direction stays if it crosses the partition. If internal, its head has $F(y)\ge H_i$ since the source is a candidate. Its tail has $\ell\le1$ thanks to the internal pair edge or entry status. Thus $\ell+h_{ij}<H_i$ and this reverse direction also stays.

Hence either at least half the parent pairs stay bidirectionally linked to $x$, or at least half the modules each retain their own entire bidirectional star to the child pairs. The argument only needs that the source part bounds true distances from above, even if a better procedure for removing false candidates is available elsewhere.
