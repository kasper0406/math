# Shortest paths with few improving exits

15 December 2026 · [Proof note](paper.pdf) · [LaTeX source](build/paper.tex) · [Automatic solver](checks/branch_auto.py) · [Lean ordering lemma](lean/ZoneSorted.lean#L9)

Compute exact single-source distances indexed by vertex. Edge lengths are nonnegative reals accessed by addition and comparison. Include both arcs for an undirected edge.

## What controls the cost

Choose an arc set $F$ where local paths are easy to compute. Take upper bounds $D$ on the distances, at most the initial costs at start vertices. A traversal supplies these bounds. Let $k$ count vertices $x$ with both of the following properties at the true distances $d$.

* The starting estimate needs correction, so $d(x)<D(x)$.
* Some arc $(x,y,w)$ outside $F$ can improve another estimate, so $d(x)+w<D(y)$.

The algorithms discover such vertices during execution. They never receive their distances or a list of their IDs. For one selected successor per row or a selected forest, time is deterministic $O(m+n+k\log(n+2))$ and space is linear. Either selection can be made in linear time. Section 5 extends the argument to a supplied linear-size tree decomposition of fixed width for $F$. That extension has a paper proof only.

A queue orders all $k$ vertices. It can expand other vertices out of order. When a forest region acquires three exits, installing a junction and replaying old arrivals keeps its future work bounded. The five-vertex example in [the tests](checks/branch_stress.py) expands vertices at costs 1, 0, 1, 2.

## A limit on this strategy

For any fixed number of preliminary relaxation passes, Section 6 constructs sparse instances on which choosing from a restricted list of subgraph sequences forces sorting. The list may have exponentially many choices with the constant specified there. The proof covers worst-input expected comparisons for the specified randomized algorithms. This is a lower bound for the restricted procedure.

The [automatic rule](checks/branch_auto.py) escapes those instances by selecting a forest from the weights. Section 8 shows how early routes with a higher eventual cost force sorting again. All these graphs admit direct linear-time indexed solutions. We have no general linear upper bound, general superlinear lower bound, or priority claim.

## Reproduce

Use the repository's [pinned Lean project](../../lean/README.md) with Mathlib available, and Python 3.10 or later. Run from this directory without Python optimization.

```sh
python3 -B checks/verify.py
python3 -B checks/branch_check.py
python3 -B checks/forest_check.py
python3 -B checks/branch_stress.py
python3 -B checks/auto_check.py
```

All six Lean modules compile in a fresh temporary directory. The runner checks 33 axiom reports and replays the modules with Lean's checker.

| Certificate | Scope |
|---|---|
| [Expansion and final solve](lean/ZoneBranch.lean#L104) | Given the row, contact and routing invariants, a minimum removal is exact. The terminal free closure gives exactly the original optima. |
| [Replay](lean/ZoneReplay.lean#L10) | Earlier sends remain covered at a new junction. Other lemmas check dominance, charging and arithmetic given counts. |
| [Order and layers](lean/ZoneSorted.lean#L9) | Every cheaper genuine trigger has already been expanded, plus one-step propagation and closure bounds. |
| [Counting](lean/ZoneWords.lean#L79) | A different half of the inputs may be decoded in order at each leaf of a ternary comparison tree. |

The construction of valid execution traces, region decomposition, queue implementation and complexity, reduction from graphs to decoded leaves and probabilistic argument are on paper. Lean does not execute or verify Python. Tests compare against a separate heap implementation on 19,683 three-vertex cases, 10,125 asymmetric forest cases and 7,400 pseudorandom cases. The stress tests include 4,096 wrong estimates with no improving exits and a permutation recovered after four preliminary passes. The large-menu probability estimate is analytical.

From the checks directory call `branch_auto.solve(n, edges, seeds)` for the automatic forest or `branch_walk.shortest(n, edges, seeds)` for the single successor. Give integer IDs from zero, arc triples and a list of starting costs with `None` elsewhere. Use integers or fractions for exact arithmetic. Both return indexed answers and work counters. In the automatic version, work counters use IDs after unreachable vertices are removed. [Explicit forests](checks/branch_forest.py) take links with optional arc lengths in each direction and require only reachable vertices.

See [Chaudhuri and Zaroliagis](https://pure.mpg.de/rest/items/item_1833339_5/component/file_1857922/content) on small treewidth, [Saunders and Takaoka](https://www.sciencedirect.com/science/article/pii/S0304397506007328) on nearly acyclic graphs, [Grishin and Zabokritskiy](https://arxiv.org/abs/2611.29660) on DFS exceptions, [Haeupler et al.](https://arxiv.org/abs/2311.11793) on distance ordering and the [earlier note on simultaneous corrections](../Simultaneous-corrections-for-shortest-paths-December-15-2026/).
