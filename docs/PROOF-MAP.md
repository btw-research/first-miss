# What three readings can certify

[Back to the experiment](../README.md) · [Lean statements](../formal/Mapping/Grid.lean) · [Build and replay](#build-and-replay)

Number the outputs from $0$ to $K$. A proposed list $z$ rounds the exact position $im/K$ to the nearest integer, with ties to even. A competing sampler may choose **any real slope and intercept** but must keep the same rounding rule throughout, either floor or nearest with ties to even. The endpoint IDs $0$ and $m$ are known.

The Lean proofs concern this mathematical model. They take the measured list as given. Floating-point evaluation, the Python programs, the use of the video processor and the finite sweep have separate experimental checks.

## Nine results in `Mapping.Grid`

| Question | Lean statement | Scope |
|---|---|---|
| Is the proposed list attainable? | [`inside`](../formal/Mapping/Grid.lean#L49-L54) | Exact slope $11/10$ with centered cells |
| Could a different straight line explain the sampled IDs? | [`outside`](../formal/Mapping/Grid.lean#L28-L46) | Three specified full IDs exclude both rules |
| What do the first three markers prove? | [`certificate`](../formal/Mapping/Grid.lean#L68-L94) | Under the model, the endpoints and three even bits determine all 61 IDs |
| How can the check pass anyway? | [`passes_but_differs`](../formal/Mapping/Grid.lean#L96-L100) | The supplied trace agrees at the probes, differs at 55 and lies outside the model |
| What does moving one probe guarantee? | [`repair`](../formal/Mapping/Grid.lean#L102-L150) | Exact agreement is equivalent to passing the shifted checks within the model enlarged by this one observed list |
| Can a floor sampler match any two readings? | [`two_interpolate`](../formal/Mapping/Grid.lean#L184-L222) | Closed cells with the proposed line centered at both endpoints |
| Can those two readings hide a different list? | [`two_fail`](../formal/Mapping/Grid.lean#L224-L238) | Any two full readings on the 61-output grid |
| When is three optimal? | [`exact_three`](../formal/Mapping/Grid.lean#L240-L283) | An endpoint-centered nearest-even proposal with no affine floor representation |
| Which triples work? | [`choose`](../formal/Mapping/Grid.lean#L285-L340) | Alternating contacts with the stated chord and admissibility hypotheses |

For the definitions, start with [`Fits`](../formal/Mapping/Meeting.lean#L15-L20), [`Rounds` and `Competitor`](../formal/Mapping/Guard.lean#L11-L20) and [`Certifies` and `Batch`](../formal/Mapping/Pins.lean#L81-L87). The concrete example fixes the [tie key to zero](../formal/Mapping/Grid.lean#L16-L26), so an even ID wins each tie.

## Why three bits work

Here are all six exact ties in the 67-to-61 example. The sign is the direction of rounding in the proposed list. Both triples in the experiment alternate.

| Slot | 5 | 15 | 25 | 35 | 45 | 55 |
|---|---:|---:|---:|---:|---:|---:|
| Exact position | 5.5 | 16.5 | 27.5 | 38.5 | 49.5 | 60.5 |
| Nearest even ID | 6 | 16 | 28 | 38 | 50 | 60 |
| Rounding direction | + | − | + | − | + | − |
| Rounded-step ID | 6 | 16 | 28 | 38 | 50 | 61 |

Write the proposed line as $L(i)=im/K+1/2$. A chosen ID $z_i$ corresponds to a cell $[z_i,z_i+1]$. A floor sampler excludes the upper wall. A nearest-even sampler shifts its line up by $1/2$ in these coordinates and admits either wall exactly when $z_i$ is even.

The line for any admissible competitor lies within the endpoint cells at both ends. Linear interpolation puts it between $im/K$ and $im/K+1$ throughout. Its integer output is therefore at most one away from $im/K$. At a half-integer position only two consecutive IDs are possible, so **one parity bit identifies the full ID**.

At three ties where the rounding errors alternate, a matching competitor's displacement from $L$ has one weak sign at the outer points and the opposite weak sign at the middle point. Its middle value is a weighted average of the outer values with strictly positive weights. All three must vanish. The lines coincide everywhere. One contact lies at an upper wall, excluding floor. The even-tie rule determines all remaining IDs.

For a reduced step $a/b$, ties require even $b$. They occur first at $b/2$ and every $b$ positions thereafter. Adjacent ties have opposite rounding errors because the advance $a$ is odd. If at least three ties exist and the suspect has zero-based ordinal $j$, [`probe_tie`](../src/grid.py) uses the first three for $j<3$. Otherwise it uses $(1,2,j)$ for odd $j$ or $(0,1,j)$ for even $j$. These choices retain alternation.

## Why two full IDs can fail

Choose two positions $i,j$ and draw a line $H$ through the centers of their proposed cells. Use a constant if both choices coincide. For a sufficiently small positive $\varepsilon$, the line

$$
(1-\varepsilon)L+\varepsilon H
$$

lies strictly inside both chosen cells. The endpoints stay inside their cells because $L$ starts at the centers there. Taking floors agrees at all four positions. If no floor representation of $z$ exists, this list differs somewhere else.

The Lean batch result uses fixed positions. The same lower bound follows for a deterministic adaptive verifier by considering its path on the proposal. Take the two positions on that path. Identical answers make it follow that path again.

## Why the measured list is outside the model

The observed IDs at slots $25,35,55$ are $28,38,61$. With slope $u$, advancing from the first cell to the second requires $10u\le 11$. Advancing from the second to the third requires $20u\ge 22$. Both bounds must be equalities. That puts the line on the upper wall of cell 38 and the lower wall of cell 61. Floor excludes the upper wall. Nearest-even excludes the lower wall of the odd cell.

## How the sweep classifies lists

The [classifier](../src/grid.py) eliminates the intercept. For every pair $i<j$, the slope must lie between

$$
\frac{z_j-z_i-1}{j-i}
\quad\text{and}\quad
\frac{z_j-z_i+1}{j-i}.
$$

Floor excludes both endpoints. Nearest-even includes them exactly when both IDs are even. Intersect all these intervals using integer cross-products. For a surviving slope the permitted intercepts form a finite family of pairwise intersecting intervals on a line. The greatest lower limit and least upper limit therefore admit a common point, including the boundary rules.

This is a written argument for the algorithm. The [independent check](../tests/check_grid.py) instead tries the rational slopes at which two intercept boundaries cross, an interior slope between consecutive crossings and a slope in each exterior region. Within each region the order of the boundaries is fixed.

## Build and replay

Use Git and [elan](https://github.com/leanprover/elan). The [toolchain](../formal/lean-toolchain) and [Lake manifest](../formal/lake-manifest.json) pin Lean 4.19.0 and mathlib 4.19.0 with its dependencies. Allow network access and several GiB for the first build. Start in a clean checkout at the repository root.

```sh
cd formal
lake exe cache get
lake build Mapping
lake env lean -j1 -DwarningAsError=true --run scripts/Coverage.lean roots.txt
lake env lean -j1 -DwarningAsError=true --run scripts/Replay.lean -- --grouped roots.txt
```

[Coverage](../formal/scripts/Coverage.lean) compares the [public theorem inventory](../formal/roots.txt) with the compiled modules imported by [`Mapping.lean`](../formal/Mapping.lean). It checks the transitive axioms of safe local declarations. The allowed set is `Classical.choice`, `Quot.sound` and `propext`. Look for `coverage` followed by `OK`.

[Replay](../formal/scripts/Replay.lean) rechecks safe local declarations, including private proofs, over the imported library environment. It separately checks additional proofs stored under shared names. Its final `replayed` row should agree with the public theorem and safe declaration counts from coverage. The Lean installation and imported libraries remain trusted.

This revision replayed 91 public roots and 392 safe local declarations. After changing proof scope, generate a candidate list with `lake env lean -j1 -DwarningAsError=true --run scripts/Coverage.lean -- --emit roots.new` in `formal/`. Use a new filename, review the differences from `roots.txt`, then rerun coverage and replay on the intended inventory.
