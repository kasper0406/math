# Repeated nine-edge detours force a sorting repair

[Solver](checks/kite_wave.py) · [Local order](checks/support.py) · [Strict repair](checks/merge_repair.py)

For `mode="menu"`, `budget=6` and `wave="adaptive"`, there are sparse directed graphs on $10k+2$ vertices where the final comparison heap emits a hidden permutation of $k$ prices. The deterministic worst case for this execution rule is therefore $\Omega(k\log k)$. The proof uses the two consecutive fronts with three passes, one `by_price` sweep, one `greedy` sweep and no extra waves. A different schedule can solve these inputs in linear time.

The [last section](#a-positive-length-side-contact-obstructs-the-default) extends the construction to the default schedule with $11k+2$ vertices.

## Family

Take $k\ge152$, $t=9k$, chain vertices $0,\ldots,t$, a separate source $s$, and $k$ leaves. Put

* both directions between consecutive chain vertices, at cost one,
* $x\to x+9$ of cost 18 for $x=0,9,\ldots,t-9$,
* $s\to i$ of cost $i+9\lceil i/9\rceil$ for all chain vertices,
* for leaf $b$ with parameter $0<v_b<1$, put $t\to b$ at $v_b$, $b\to t$ at one and $s\to b$ at $2t+9+v_b$.

Use distinct $v_b$ in arbitrary order. A common factor $2k$ makes all prices integral for $v_b=\pi(b)/(2k)$ with $\pi$ a permutation of $1,\ldots,k$. The formulas generate inputs. The algorithm only compares and adds costs. The optimal labels are $i$ and $t+v_b$, witnessed by the forward chain and satisfying all arc inequalities. Write **error** for the current label minus this optimum.

## What enters one phase

Let $p$ be the end of the exact chain prefix, a multiple of 27. Let $R=(t-p)/9$. We use phases with $R\ge5$. At the start of the phase the chain error at $i$ is

$$
 E_p(i)=9\max(0,\lceil(i-p)/9\rceil).
$$

Each leaf has error $9R+9$. All chain and leaf arcs from $p$ onward are present. For the first phase $p=0$ by one-hop initialization. Later phases work on a suffix starting strictly before $p$. Arcs from the earlier exact part of this suffix do not improve any head except $p\to p+1$. In particular the chord $p\to p+9$ ties its target.

The simultaneous relaxation in `reduce` lowers the error by nine at precisely the chain roots $p+1+9j$ for $0\le j<R$ and at all leaves. Its least improved price is $\beta=p+1$. The first phase could also start with leaf spokes $2t+v_b$, in which case those leaves are unchanged and already have the required post-relaxation prices.

All forward unit arcs from $p+1$ onward enter the territory search and have zero nonnegative slack. From each chain root except the last, walk forward until the first change of owner. This occurs by the next root. The paid label on that exit tail is zero because the root starts at zero and the repaired labels obey every same-owner inequality. Thus each of these $R-1$ roots leaks its entire gain of nine. Every leak is at most nine. It follows that `total` is at least $9(R-1)$ and every tested `cap` is at least $9(R-2)$.

Write $a$ for the prices after the simultaneous relaxation and $U$ for the prices before it. Every arc inside the chain suffix $p+2,\ldots,t$ and its leaves, and the arc $p+1\to p+2$, satisfies

$$
 \beta+w<a(y),\qquad U(x)+w-a(y)\le11<9(R-2).
$$

For the second inequality a reverse unit arc spans either a jump of ten between old prices or an ordinary step of one into a newly improved head. The jump ends at a root and hence its reverse points into a nonroot. A chord spans 18 and enters a nonroot. A reverse leaf link contributes $10+v_b$. The first inequality follows from the suffix prices, including that the first remaining chord enters $p+18$. These arcs have $U(x)>\beta$ and all their tails are reached. The floor is at most $\max(\beta,U(x)-9(R-1))$ there. Both retention tests therefore pass.

The reverse arc into $p+1$ cannot pass since the head has price $\beta$ and all relevant floors are at least $\beta$. The preceding exact prefix sends no retained arcs. Consequently $p+2$ is marked by the violation from $p+1$, and the collective search blocks the entire suffix and its leaves as one strong component. The certified incoming offer sets the price at $p+2$ to its true value. This is the unique least price in the component.

## The behavior of one window sweep

Put $A_j=p+9+9j$ for $0\le j<R$, so $A_{R-1}=t$. The first front travels exactly from $p+2$ to $A_0$. Each chord makes the next $A_{j+1}$ appear one round after $A_j$. At first processing, $A_j$ has error $9j$. A forward step preserves error, a backward step adds two, and a chord adds nine.

Here is the induction for one nine-step interval from $A_j$ to $A_{j+1}$. Number rounds relative to the appearance of $A_j$. Subtract $9j$ from the errors within this interval. At the outset the left endpoint has relative error zero, offset one has nine, and offsets two through nine have 18. The two fronts meet as follows.

| Relative round | Offsets in the new front | Relative errors on arrival |
|---:|---|---|
| 0 | 0 | 0 |
| 1 | 1, 9 | 0, 9 |
| 2 | 2, 8 | 0, 11 |
| 3 | 3, 7 | 0, 13 |
| 4 | 4, 6 | 0, 15 |
| 5 | 5 | 0 |

All these offers improve the old prices. The chord gives the relative nine at offset nine, and the return steps increase that offer by two per step. At offset five the forward offer wins. In relative round five the window contains offsets four, six and five. Three passes suffice for the forward offer to improve six and then seven. Seven's last processing was in round four. Eight therefore keeps relative error 11, and nine keeps nine. No later window of this interval can forward the improvement from seven. Neighboring intervals start by sending the chord from their left anchor and can only return a more expensive offer to that anchor. Leaf returns are also more expensive. These observations justify the table simultaneously on all intervals, independently of ties in the queue order.

## Why the two subsequent sweeps restore the profile

In `by_price` the frozen prices strictly increase from offset zero through eight, while offset nine precedes eight because its price is smaller by one. Thus the left price reaches offset eight and then nine, but nine has already sent its old price. At each shared anchor the update from the preceding interval comes only after that anchor's own send. The chords, whose source sent the earlier price, give no further gain. After this sweep the entire interval of offsets **one through nine** has error $9j$. Each leaf has error $9(R-1)$ from the earlier send at $t$.

Now the violating tails are exactly $A_1,\ldots,A_{R-1}$, the last because its leaves can improve. All of these tails are queued before `greedy` starts transmitting. They send before the interior of a preceding interval can carry a correction to them. Each such anchor sends its current error $9(j-1)$ forward, including to its leaves when it is $t$. Its chord merely ties the next anchor. The forward correction traverses the interval through offset nine, but the next anchor has already been processed and cannot resend. Reverse steps do not improve the preceding prices. The new interval errors at offsets one through nine are therefore $9\max(0,j-1)$. The prefix through $p+27$ is exact. This gives exactly $E_{p+27}$ on the chain and error $9(R-2)$ on every leaf, as required for the next induction step. A strict violation remains when $R\ge5$.

## Credit and comparisons

The initial mass is $M=41k+3$. In the phase with prefix $p$ the blocked component has $10k-p-1$ sites, $2(t-p-2)$ unit chain arcs, $R-1$ chords and $2k$ leaf arcs. Its mass, charged if recursion occurs, is

$$
 H_p=31k-28p/9-6.
$$

The first seven phases cost $M+\sum_{j=0}^5 H_{27j}=227k-1293$. An eighth would cost $258k-1803$ cumulatively, exceeding the credit $246k+18$ for $k\ge152$. Depth permits these seven phases, and all have $R\ge5$. In the seventh phase the component starts at 164, contains $10k-163$ sites and has an exact prefix ending at 189 after the sweeps.

`repair` scans the supplied prices and heaps every strict improvement. Each incorrect site must improve and is popped at its final price. This follows by the first nonexact vertex argument on a shortest path, since already exact sites have sent their correct prices and every lowered label is in the heap until extracted. No exact site improves. Hence the heap pops exactly $10k-189$ sites. In particular it emits the leaves at $t+v_b$ in increasing order. The sequence of popped identities is fixed on each comparison transcript, so there must be at least $k!$ transcripts. This proves the claimed worst-case comparison cost for this specific driver. The indexed output itself does not demand that order.

## Finite cross-check

In-memory runs with audit enabled, $v_b=(k-b+1)/(2k)$ for leaf numbers $1,\dots,k$, and all costs scaled by $2k$ gave the following results. These are separate checks of the calculation. The final section treats the default schedule.

| $k$ | Phases | Charged mass | Sites in final repair | Popped sites |
|---:|---:|---:|---:|---:|
| 151 | 8 | 37155 | 1320 | 1294 |
| 152 | 7 | 33211 | 1357 | 1331 |
| 153 | 7 | 33438 | 1367 | 1341 |
| 256 | 7 | 56819 | 2397 | 2371 |
| 512 | 7 | 114931 | 4957 | 4931 |

## What happens after the extra cheap-link pass

The default `wave="fresh"` adds one trial after `by_price` and before `greedy`. The simpler `wave="relay"` uses cheapest arrivals and cheapest departures. On the original unit chain every forward link is a cheapest arrival, and the extra traversal from the exact prefix corrects the chain in one pass. Each terminal is then reached at its optimum. The observed heap count is zero.

Change the reverse **chain** costs to $1/2$, retaining forward cost one, chord cost 18 and all leaf data. The preceding proof for `adaptive` still goes through. The numerical retention bounds only improve. Each backward step now adds $3/2$ to the error. The right-hand errors 11, 13 and 15 in the table become $10.5,12,13.5$. Offset five is still won by the left front. Offset eight now has price one half higher than offset nine at the frozen comparison. The same ordering argument and counts follow.

In `relay` the wave starts at $p+2$, reaches $p+3$ and stops advancing. The departure $p+3\to p+4$ costs one. The reverse departure to $p+2$ and the arrival from $p+5$ to $p+4$ each cost $1/2$. No trial price changes. In `fresh` we choose the cheapest departure **among destinations still unseen at the start of this row**. This passes every forward link in succession, since its reverse competitor now leads to a discovered site. The more expensive chords do not qualify. The terminal arrivals are individually cheapest. Thus even with these return costs `fresh` solves the family without heap repair.

### A positive-length side contact obstructs the default

Keep the half-cost returns. For each $x=9j+3$ with $0\le j<k$ add a private site $z$ with $x\to z$ of cost $\epsilon=1/(2k)$, $z\to x$ of cost one, and a source spoke of price $x+9(j+1)+\epsilon$. The same scaling by $2k$ suffices. The optimum at $z$ is $x+\epsilon$. The source-to-zero arc still costs zero.

The inductive state at phase entry extends by $U(z)=U(x)+\epsilon$. The simultaneous relaxation leaves these sites unchanged. They are never marks during the initial reduction, their two incident directions pass the same retention tests on the remaining suffix, and they cannot affect ownership along the chain. In particular any path that enters such a side site can only return to the same chain vertex. Its nonnegative slacks cannot spoil the zero-paid forward paths forcing the leaks. The sites on the exact prefix have no active influence on the suffix.

In the leading windows, offset three receives its new value from the left. Its private site joins one round later with exactly that new value plus $\epsilon$. It has no other useful departure. This inserts no extra step between the two fronts in the table. The comparison order visits offset three before its private site, with no change to the chain argument. The same applies to the partial interval beginning at $p+2$. In the `fresh` trial, $p+3$ now has the still-unseen private destination at price $\epsilon$. The departure to $p+4$ fails both tests. The wave can only visit $p+2,p+3$ and their private contact, all already exact. It sends no improvement. The only violating tails for `greedy` are therefore the original anchors. Every newly improved offset three sends to its private site at its only scan, restoring $U(z)=U(x)+\epsilon$ at the next phase. None of the three additions per site introduces a second route down the chain.

There are now $11k+2$ vertices and initial mass $45k+3$. The blocked component has $R$ additional vertices and $2R$ additional arcs. Its mass is $34k-31p/9-6$. Seven charged phases cost $249k-1428$. Eight would cost $283k-1992$, over the credit of $270k+18$ for $k\ge155$. At the end of the seventh phase the final repair has $11k-181$ sites. Exactly $11k-210$ are wrong, including every terminal leaf. The same transcript argument gives **$\Omega(k\log k)$ comparisons for the default program**. The [replay](checks/kite.txt) records the exact counts and verifies the sorted terminal prices at the heap for four sizes, including the credit boundary.

This example isolates the work caused by the scheduling and fallback policy. The private contacts could be suppressed by a preprocessing rule, and the terminal leaf values can be recovered in any order once $t$ is known. The conclusion does not extend to an algorithm with such changes or to the general shortest-path problem.
