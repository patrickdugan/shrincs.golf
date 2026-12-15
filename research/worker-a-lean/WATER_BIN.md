# Counting virtual masks along a single target

Fix the entire target before sampling q independent donors. Let V count
siblings that are known but unvisited. There are at most 48 because the
last sibling is terminal. For q = 1 there are none, by downward induction
since a single occupied parent supplies just its own pair of children.

## A simultaneous charge

Take each virtual sibling at layer i and follow its descendants for
min(10,49−i) steps. Each required vertex is virtual. A child supplied by
a different occupied parent costs one witness. Any remaining child is
known and unvisited, so it enters the next required set. Parent pairs
are disjoint in the binary prefix. In the ring the two parents sharing
a child differ by ±1/2 modulo 2203. All the descendants at distance d
lie in a cyclic interval of length 2^d and are distinct for d ≤ 10.

Give the root 1024 units, halving the weight at every split. A witness
at distance r pays 1024/2^(r+1) per supplied child. If the expansion
ends at 49 no debt remains, since all terminal known nodes are visited.
Otherwise there are at most K = max(sites(q)) remaining known nodes,
each of weight one, by the RingWindows size bound in water_windows.py.
Thus each virtual sibling requires at least 1024−K units.

At any one layer j, all active sibling subtrees are disjoint within
the last ten binary steps of the target. The parent at offset t from
the target can occur in at most one such subtree. Its cyclic distance
is at most 2^(r+1)−1, and t cannot be zero. Hence part(t) upper bounds
the per-child cost. A donor at offset x supplies at most one child at
each of the two parents x±1/2. Sum over all donor labels and layers
10 through 48 to obtain

    (1024−K) V ≤ sum score(x).

## Exponential moments

For a single donor expand the product of the factors
2^(r score(x)/1024) as products of one plus a nonnegative increment.
Group nonempty products by last selected date and position. The first
position has point mass at most ceil(2^(j+1)/2203)/2^(j+1). For a gap
d ≤ 10, the new offset equals 2^d times the old offset plus the
difference of two d-bit suffixes. Each possible endpoint has at most
one preimage. The cyclic interval in move includes all possible
differences for any target. For larger gaps use the unconditional
atom bound on d fresh bits. There is no conditioning on avoidance of
other contacts. Independence across donors raises the resulting moment
to the qth power. Markov's inequality gives tail(q,k).

Run `python3 -B checks/water_virtual_tail.py` for the geometry,
transition, monotonicity and all-load checks. The [log](audit/water_virtual_tail.log)
reports probabilities of mask counts. Neither room is tested by these
probabilities alone.
