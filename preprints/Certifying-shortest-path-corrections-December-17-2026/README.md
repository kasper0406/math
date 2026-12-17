# Certifying shortest path corrections

17 December 2026 · [Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Directed solver](checks/kite_wave.py) · [Undirected filters](checks/iris_offset.py)

For a directed graph with nonnegative real weights, the solver returns exact distances indexed by vertex. With $P$ vertices still incorrectly labeled when their respective terminal heap repairs begin, its deterministic time bound is

$$
O(m+n+P\log(2+n)).
$$

All terminal pieces are disjoint. The implementation counts $P$ as `work.ordered`. In particular, the bound is linear for $P=O((m+n)/\log(2+n))$. The default schedule can require $\Omega(n\log n)$ comparisons on sparse inputs. The general linear-time question remains open here.

## Arguments and examples

* [Directed corrections](directed.md) gives the maximal certificate for fixed labels, a bound on how much of a correction can reach other regions, the scheduling rule and the running time. On a three-region test with 2,048 steps per track, strengthening the labels reduces the largest unresolved strong component from 12,288 vertices to one.
* [Sorting example](sorting.md) proves the schedule-specific lower bound. On a graph with 512 terminal leaves, the default heap extracts 5,422 vertices and reveals all 512 leaf prices in order. The distances themselves admit a linear scan on this family.
* [Explicit maintenance](maintenance.md) embeds arbitrary directed edge deletions in changes of lower labels and bounds the cost of several ways of maintaining certificates.
* [Undirected pruning](undirected.md) proves how to certify a strictly slack return to an anchor without knowing distances at each entrance. [Partition examples](partition.md) show how the baseline test can leave a large component for every choice of parts. The cost of the residual solve is a separate question.

## Run the solver

From the `checks` directory, supply arcs as triples of tail, head and cost. Use exact costs, such as integers or `fractions.Fraction`. The solver uses comparison and addition on costs. The graph representation and counters use integer operations.

~~~python
from kite_wave import solve

d, work = solve(4, [(0, 1, 8), (0, 2, 1), (2, 1, 2), (1, 3, 0)])
assert d == [0, 3, 1, 3]
assert work.ordered == 0
~~~

The source defaults to vertex zero. Unreachable vertices get `None`. The optional `starts` vector accepts one price per vertex, with `None` for an absent start. Supply both orientations for an undirected edge.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled and the repository's [pinned Lean project](../../lean/README.md) with Mathlib available. The Python suites use the standard library. Run these commands from this preprint directory in Bash or Zsh.

~~~sh
set -eo pipefail
python3 -B checks/verify.py
python3 -B checks/kite_check.py | diff -u checks/kite.txt -
python3 -B checks/iris_check.py | diff -u checks/iris.txt -
~~~

The [directed suite](checks/kite_check.py) checks 4,096 graphs, 32,768 subsets, 1,600 mixed cases, 3,288 deletion states and structured adversarial families. See the [directed output](checks/kite.txt). The [undirected suite](checks/iris_check.py) includes 15,336 connected four-vertex graph and source choices, 1,200 mixed cases and 600 supplied partitions. See the [undirected output](checks/iris.txt).

[Lean replay](checks/verify.py) builds two modules in a temporary directory, checks 19 axiom reports and runs `leanchecker`. [Kite](lean/Kite.lean) checks the fixed-label certificate and the correction bound for traces satisfying the stated local rules. [Iris](lean/Iris.lean) checks inequalities for entrances, potentials and returns. Constructing those traces and labels from graphs, the complexity bounds, the sorting construction and the correspondence with Python are written arguments. The experiments cover finite instances.

Rebuild the PDF with `tectonic -o . build/paper.tex`. The [earlier note](../Screening-and-batching-shortest-path-corrections-December-15-2026/) treats screening and batched updates.
