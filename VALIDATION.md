> Historical relgraph record: old paths and checks describe their original context.
> For the standalone layout and fresh verification, see [MIGRATION.md](MIGRATION.md).

# cloud validation

The dated records below retain the paths, module names, namespaces, and log output
used at the time. The current project is `generalized-interval-arithmetic` in
`formalization/lean`, with package `generalized_interval_arithmetic` and namespace
`GeneralizedIntervalArithmetic`. Each rename has fresh validation appended below.

Validated on 2026-11-06 in the saved relgraph cloud environment.

## checkout and isolation

- Starting branch: `work`; starting commit:
  `c467d390a66b48618f3e1d627980e5c0a2bfcc32`.
- Starting working tree: clean.
- Pilot branch: `pilot/lean-interval-enclosure`.
- All repository changes are under `formalization/lean-pilot/`.
- No `AGENTS.md` or repository `.agents/skills` was present. The available
  `CONTRIBUTING.md`, README, and numeric contract were inspected.
- No C source, native build, native tests, release configuration, or hosted CI
  was modified. Native suites were not rerun because the change is isolated to
  the optional Lean project. Nothing was pushed, merged, or opened as a PR.

## actual results

Commands ran from `formalization/lean-pilot` with
`/workspace/lean-tools/lean-4.19.0-linux/bin` prepended to `PATH`.

| command | result |
| --- | --- |
| `lean --version` | `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)` |
| `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` | exit 0; pinned mathlib and eight transitive packages downloaded; lockfile generated |
| `lake build` | exit 0; source dependency build and `RelgraphPilot` succeeded; no warnings or errors |
| `lake env lean Audit.lean` | exit 0; all nine theorem audits list only `propext`, `Classical.choice`, `Quot.sound` |
| `lake build` (warm repeat) | exit 0; `Build completed successfully.` |
| source scan for `sorry`, `admit`, and `axiom` declarations | no matches in the two pilot Lean files |

The first build ended with:

```text
✔ [730/733] Built Mathlib.Tactic.NormNum
✔ [731/733] Built Mathlib.Data.Real.Basic
✔ [732/733] Built RelgraphPilot
Build completed successfully.
```

The audit covers `add_encloses`, `sub_encloses`, `classify_empty_sound`,
`empty_pixel_sound`, `example_bounds`, `example_classification`,
`example_empty_pixel`, `zero_boundary_unknown`, and
`unknown_does_not_imply_root`, all in namespace `RelgraphPilot`. None depends on
`sorryAx` or any newly declared axiom. The three listed axioms are the standard
Lean/mathlib foundations, not project-specific assumptions.

Full local execution logs are at `/workspace/lean-tools/pilot-build.log` and
`/workspace/lean-tools/pilot-audit.log`; these are environment-local evidence,
not required source files.

## network and persistence limitations

The runtime reported current observations, an enforced restricted HTTP policy,
the package-manager preset, and no configured credentials or VPN. The official
Lean release and GitHub dependency downloads succeeded through the inherited
proxy and CA configuration.

The pinned mathlib cache client targets
`https://lakecache.blob.core.windows.net/mathlib4`, whose host is absent from the
effective allowlist. Cache fetching was therefore **not attempted**. Dependencies
were compiled from source instead. This was a configuration limitation, not an
observed denied request, and it did not prevent validation. No access restriction
was bypassed, no approval was requested, and no network policy was changed.

There is no remaining build blocker in this instance. A warm rebuild worked;
reuse or persistence across a newly launched cloud task has not been tested.
The toolchain and `.lake` contents are not committed, so a fresh environment must
install the pinned toolchain and fetch/build the locked dependencies again.

This validates the abstract proof only. It does not establish floating-point
enclosure or implementation correctness; see the scope and limits in `README.md`.

## conditional rounding follow-up (2026-11-06)

Continued from local commit `7d1218644551bb32952c8211f96bfddb96eb1156` on the same
pilot branch, with a clean starting tree. The existing toolchain and dependency
build were available in this resumed environment. No package or toolchain changes
were needed, and the original `RelgraphPilot.lean` proofs remain unchanged.

John explicitly allowed assuming rounding modes and asked to check before
complicating FP assumptions. Accordingly, `RoundedPilot.lean` proves the
consequence of two local outward-rounding inequalities. IEEE 754 is the reference
for the intended directions. This is not an unconditional FP implementation
proof. The README states the assumptions, format interpretation, and edge cases.

- `lake build`: exit 0, `Built RoundedPilot`, `Build completed successfully.`
- `lake env lean Audit.lean`: exit 0. All 13 audited declarations (12 theorems
  and the new interval constructor) depend only on
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or new axioms.
- No new dependencies, network-policy changes, application-build changes, or
  hosted workflows. No build blocker or denied action occurred.

The new theorem names are `rounded_add_encloses`, `rounded_add_empty_pixel`, and
`halfway_candidate_bounds`, in namespace `RelgraphPilot`. `roundedAdd` is the
constructor. The pilot's default `lake build` now includes both proof modules;
the root application/native build remains independent.

## compositional evaluator milestone (2026-11-06)

Started from `121a221e0016ec321160223745d37ed94c6b0f70` on
`pilot/lean-interval-enclosure`, with a clean tree. The existing toolchain and
dependency objects were reused. The earlier proof sources, dependency lockfile,
and Lean pin are unchanged; no new packages or FP models were installed.

Implemented the exact evaluator, partial real semantics, guarded division,
structural enclosure theorem, zero-exclusion theorem, and a conditional
directed-rounding adapter. `EVALUATOR.md` states the exact scope and assumptions.

Final commands, run in the pilot directory with the same pinned `PATH`:

| command/check | observed result |
| --- | --- |
| `lake build` | exit 0; `EvaluatorPilot`, `EvaluatorRounding`, and `EvaluatorExamples` built; `Build completed successfully.` |
| `lake env lean Audit.lean` | exit 0; 44 audited declarations, all using only `[propext, Classical.choice, Quot.sound]` |
| audit coverage check | every public theorem in the four new Lean modules appears in `Audit.lean` |
| source scan | no `sorry`, `admit`, new `axiom`, or `native_decide` in the pilot Lean sources |
| `git diff --check` | exit 0 |
| diff against prior commit for native files, earlier proof sources, and dependency pins | no changes |

Full audit output: `/workspace/lean-tools/evaluator-audit.log` (environment-local).
The audit includes the concrete examples and the synthetic widening backend's
proved contracts. Generic backend/rounding assumptions remain explicit theorem
parameters; the axiom audit does not mean those hypotheses have been verified for
hardware or C code. The exact backend's contract is proved, not assumed.

During development, ordinary `decide` could not unfold some rational order
instances, and broad `norm_num` simplification hit heartbeat limits on guarded
examples. Final finite computations use `decide +kernel`, which reduces and
checks the decision procedure in Lean's kernel. No native-evaluation axiom or
increased heartbeat limit was introduced. These proof-script issues are resolved;
the final build reported no warnings or errors.

The denominator guard is proved to exclude zero on success and to return unknown
for zero-containing intervals, including zero endpoints. Real semantic division
requires a nonzero denominator; `1/0` is proved to have no semantic value.
The dependency-loss example is separately proved defined at every real point,
so unknown is demonstrably not an undefinedness verdict.

No remaining build blocker or denied action. Application/release files and hosted
CI remain untouched. No push, PR, or merge was performed. The only FP contracts
are the previously authorized outward endpoint inequalities, now conditional on
successful optional finite conversion. No exceptional-value semantics or
implementation-correctness claims were added.

## durable naming and fresh validation (2026-11-06)

Starting commit: `16fc1d2b2f2ff88ddbeae8ef9e224c09171c2b9b`. The earlier records
above preserve the original names and logs; their no-push/no-PR statements refer
to those earlier validation runs. PR #10 was subsequently opened in
`funge/relgraph`. This rename updates that PR on its existing branch
`pilot/lean-interval-enclosure`; neither the repository nor the PR branch is
renamed.

| prior name | current name |
| --- | --- |
| `formalization/lean-pilot` | `formalization/lean` |
| package `relgraph_lean_pilot` | `interval_graphing` |
| namespace `RelgraphPilot` | `IntervalGraphing` |
| module `RelgraphPilot` | `Intervals` |
| module `RoundedPilot` | `RoundedAddition` |
| module `EvaluatorPilot` | `Evaluator` |

`IntervalOps`, `EvaluatorRounding`, `EvaluatorExamples`, and `Audit` retain their
descriptive module names. Imports, audit targets, Lake targets, and current
documentation use the new names. Actual repository references remain accurate.

Fresh commands ran from `/workspace/relgraph/formalization/lean`, using the same
pinned toolchain and dependencies:

- `lake build`: exit 0; rebuilt `Intervals`, `RoundedAddition`, `IntervalOps`,
  `Evaluator`, `EvaluatorRounding`, and `EvaluatorExamples` without warnings or
  errors; `Build completed successfully.`
- `lake env lean Audit.lean`: exit 0; all 44 declarations now appear under
  `IntervalGraphing`, with only `[propext, Classical.choice, Quot.sound]`.
- Source comparison with the starting commit: all seven Lean files are identical
  after the intended module/namespace substitutions and introductory comment
  rename. No proof statements, assumptions, or proof bodies otherwise changed.
- Dependency manifest comparison: only the root package name changed; dependency
  revisions and the toolchain pin are unchanged.
- `git diff --check`: passed. Changes remain confined to the Lean project.

Fresh logs are `/workspace/lean-tools/interval-graphing-build.log` and
`/workspace/lean-tools/interval-graphing-audit.log`. Earlier log paths are retained
above as historical evidence, not rewritten to suggest they used today's names.
No remaining build blocker or denied action occurred.

## broader project name and fresh validation (2026-11-06)

Starting commit: `b23aca4d293821275d8684fae2677b858275c70f`. The project is now
named `generalized-interval-arithmetic`, with Lean namespace
`GeneralizedIntervalArithmetic` and Lake identifier
`generalized_interval_arithmetic`. This replaces the earlier `IntervalGraphing`
namespace and `interval_graphing` package name. The directory remains
`formalization/lean`; descriptive module names, repository identity, and the PR
branch remain unchanged. Prior dated records above retain the names and logs
actually used in those runs.

Fresh validation from `/workspace/relgraph/formalization/lean`:

- `lake build`: exit 0; all six proof/example modules rebuilt successfully,
  without warnings or errors.
- `lake env lean Audit.lean`: exit 0; all 44 audited declarations are under
  `GeneralizedIntervalArithmetic` and use only
  `[propext, Classical.choice, Quot.sound]`.
- All seven Lean files match the starting commit after only the namespace
  substitution. Proof statements and bodies are otherwise unchanged.
- The dependency lockfile changed only its root package identifier. Toolchain
  and dependency revisions are unchanged.
- `git diff --check`: passed. Application, release, and hosted CI files are
  unchanged; no new assumptions or dependencies were introduced.

New environment-local logs:
`/workspace/lean-tools/generalized-interval-arithmetic-build.log` and
`/workspace/lean-tools/generalized-interval-arithmetic-audit.log`.
No remaining blocker or denied action. This update is for PR #10; no repository
rename or merge is part of the change.

## segment presence milestone (2026-11-06)

Started from merged main commit `158074aaf8df30242efd5b5c40a562bdcacfafd7` on
`feat/segment-presence`. Added `Presence`, `ExpressionContinuity`, and
`PresenceExamples`; `PRESENCE.md` records the exact guarantees and assumptions.

- `lake build`: exit 0. The additional topology dependencies from the existing
  mathlib pin were compiled locally, followed by all three new modules. Final
  output: `Built PresenceExamples`, `Build completed successfully.` No warnings
  or errors remained.
- `lake env lean Audit.lean`: exit 0; all 64 declarations use only
  `[propext, Classical.choice, Quot.sound]`.
- Kernel-checked examples prove a root of `x*x-2` and `(x*x-2)/(x+1)` in
  `[1,2] × {0}`. For `1/x` on `[-1,1] × {0}`, opposite endpoint signs are proved,
  the domain guard rejects the box, and absence of any defined root is proved.
- The specialized presence theorem derives continuity and definedness from
  successful interval evaluation. Only the generic curve theorem takes them as
  explicit premises. Directed rounding uses the existing enclosure contracts;
  it is not assumed continuous.
- `git diff --check`: passed. Existing proof sources, dependency pins, native
  application/build files, and hosted CI are unchanged.

Fresh logs: `/workspace/lean-tools/presence-build.log` and
`/workspace/lean-tools/presence-audit.log`. Real-valued semantic functions are
marked `noncomputable`; interval calculations remain rational and executable.
The pole counterexample required a separate lemma about a defined denominator
to avoid dependent-elimination issues in the proof script; the final proof is
fully checked. No new axiom, placeholder proof, or native-evaluation axiom is
used. No remaining blocker; no merge is authorized for this milestone.

## conservative segment checker milestone (2026-11-06)

Started from `6a00fffa3b6222592ee799db02e60639eb2d2b4b` (PR #11's presence
milestone) on `feat/segment-checker`. This is a reviewable follow-on to that PR,
not a merge of it. Added an executable supplied-segment checker and the
`empty`/`present`/`unknown` classification API.

- `lake build`: exit 0; `PresenceChecker` and `PresenceCheckerExamples` built
  successfully, with no warnings or errors.
- `lake env lean Audit.lean`: exit 0; all 79 audited declarations use only
  `[propext, Classical.choice, Quot.sound]`.
- Audit coverage check: every public theorem in all five presence/continuity/
  checker modules is included in `Audit.lean`.
- Ten kernel-checked controls cover both sign orientations, rational presence,
  positive-constant emptiness, poles, invalid endpoints, endpoint and degenerate
  roots, uncertain signs, and conversion failure.
- `certifySegment_sound`, `classifyWithSegment_empty`, and
  `classifyWithSegment_present` prove the decisive outcomes. The separate
  `empty_disallows_presence` theorem rules out contradictory certificates under
  the same backend contract.
- `git diff --check`: passed. No source uses `sorry`, `admit`, a new axiom, or
  `native_decide`. Dependencies, prior mathematical proofs, application builds,
  and hosted CI are unchanged.

Logs: `/workspace/lean-tools/segment-checker-build.log` and
`/workspace/lean-tools/segment-checker-audit.log`. There are no new FP assumptions:
rounded backends still use only the existing successful finite-conversion
enclosure inequalities. No root-search, completeness, or implementation guarantee
is claimed. No remaining blocker; this milestone is pushed for review without
merge authorization.

## finite candidate search milestone (2026-11-06)

Started from `f0ede151037f1ba59ab9ae99778b2d9c3f7b416b` (PR #12's checker
milestone) on `feat/finite-segment-search`. Added `SegmentSearch` and
`SegmentSearchExamples`; `SEGMENT_SEARCH.md` describes the finite-list API and
optional eight-segment policy. This change is stacked on the unmerged checker
PR, not a merge of the earlier milestones.

- `lake build`: exit 0; both new modules built with no remaining warnings or
  errors. The final output was `Built SegmentSearchExamples` and
  `Build completed successfully.`
- `lake env lean Audit.lean`: exit 0; all 106 audited declarations use no axioms
  beyond `propext`, `Classical.choice`, and `Quot.sound` (some use only `propext`).
- All public theorems in the two new modules are covered by the audit.
- Search proofs cover returned-candidate membership, certification, defined-root
  soundness, exact finite-list success/failure characterization, and append
  priority. Midpoint bounds, generated-endpoint containment, and list length
  eight are proved. Both classifier outcomes have soundness proofs.
- Twelve example theorems include a certified circle, invalid-candidate skipping,
  an empty list, poles, degenerate/shifted boxes, conversion failure, and a
  tangency whose defined root is proved despite an unknown search result.
- `git diff --check`: passed. No new axiom, placeholder proof, or native proof
  shortcut. Existing proofs, dependency/toolchain pins, application/release
  files, and hosted CI remain unchanged.

Logs: `/workspace/lean-tools/segment-search-build.log` and
`/workspace/lean-tools/segment-search-audit.log`. No FP assumptions were added;
midpoint construction uses exact rationals and assumes no machine representability.
No remaining blocker. Subdivision, root-search completeness, and implementation
refinement are outside this bounded milestone; no merge is authorized.

## bounded subdivision milestone (2026-11-06)

Started from `b750c95f4c33eca8767d8ca745556e3b73359b71` (PR #13's finite
search milestone), on `feat/bounded-subdivision`. Added `Subdivision` and
`SubdivisionExamples`; `SUBDIVISION.md` relates this bounded policy to Tupper
§4.2.5–4.2.6 and distinguishes it from a transcription or completeness result.
This milestone is stacked on the still-open PR #13; no prior PR was merged.

- `lake build`: exit 0, with `Built Subdivision`, `Built SubdivisionExamples`,
  and `Build completed successfully.` No remaining warnings or errors.
- `lake env lean Audit.lean`: exit 0. All 130 audited declarations use no axioms
  beyond `propext`, `Classical.choice`, and `Quot.sound`; some use fewer or none.
  Every public theorem in both new modules is included in the audit.
- Thirteen new general theorems cover child containment, exact closed coverage,
  shared boundary membership, defined-root coverage on both axes, sound result
  aggregation and transport, local and recursive classifier soundness, both
  decisive corollaries, and budget-zero behavior.
- Eleven example theorems check absence recovered by subdivision, tangency
  presence recovered at depth three (but not depth one), pole conservatism,
  degenerate boxes, conversion failure, and conservative aggregation. Concrete
  calculations use `decide +kernel`; existence/absence corollaries use the
  general soundness theorems.
- `git diff --check` passed. Source scans found no `sorry`, `admit`, newly
  declared axioms, or `native_decide`. No existing mathematical proof,
  dependency/toolchain pin, native build/release file, or hosted CI was changed.

Logs: `/workspace/lean-tools/subdivision-build.log` and
`/workspace/lean-tools/subdivision-audit.log`. No new FP assumptions or machine
representability requirement. Structural recursion bounds depth and terminates
on degenerate boxes. Unknown remains possible; no completeness, convergence,
performance, root-coordinate, or implementation theorem is claimed. There is no
remaining blocker. This milestone is prepared for review without merging.

## parameter-dependent bounds and domains milestone (2026-11-06)

Started from `56cf5b90866147a4088fdca227270aea79926c70` (PR #14) on
`feat/linear-interval-domains`. Adds `LinearIntervals`, `PartialEnclosures`, and
`GeneralizedExamples`. This PR is stacked for review; none of the open milestones
was merged. The new mathematical modules import ordinary interval foundations,
not the graph-search or subdivision modules.

- `lake build`: exit 0. Final output includes `Built PartialEnclosures`,
  `Built GeneralizedExamples`, and `Build completed successfully.`
- `lake env lean Audit.lean`: exit 0. All 161 audited declarations use only
  subsets of `propext`, `Classical.choice`, and `Quot.sound`. All 10 linear-interval
  theorems, eight partial-enclosure theorems, and 13 new example theorems are
  included. No warnings or errors remain in this build.
- Linear arithmetic proves endpoint-order sufficiency, affine arithmetic
  interpretation, constant/exact embeddings, addition/subtraction inclusion,
  sound hull conversion, and exact affine cancellation.
- Partial-domain contracts prove definite existence, impossible-domain absence,
  definite non-collapse, collapsed-bound absence, restriction, partial addition,
  zero exclusion, and the linear-function bridge. Domain-analysis premises are
  explicit; no automatic domain or continuity analyser is claimed.
- Examples include ordinary versus dependent cancellation, an explicitly
  partial reciprocal, a total jump with opposite signs and no zero, unknown
  domains compatible with both empty and total relations, and composition.
- `git diff --check` passed. All top-level Lean sources were scanned for `sorry`,
  `admit`, `native_decide`, and axiom declarations; none occur. Existing proofs,
  dependency/toolchain pins, native application/release files, and hosted CI
  were not changed.

Logs: `/workspace/lean-tools/generalized-build.log` and
`/workspace/lean-tools/generalized-audit.log`. `GENERALIZED_INTERVALS.md` cites
Tupper §2.9.3, §2.9.7, §2.11, §2.12 and §3.2.18 and explains the exact relationship
and exclusions. Rational linear bounds are implemented; arbitrary functional
bounds and predicate domains are semantic interfaces. No additional FP
assumptions, bit-level claims, or continuity inference is introduced. No remaining
blocker; multiplication/linearization and executable domain analysis remain
future work, rather than incomplete obligations of this milestone.

## linear multiplication milestone (2026-11-06)

Started from `892e35025fbe2297e90d5307baed416b88b26d47` (PR #15), on
`feat/linear-multiplication`. Adds `LinearMultiplication` and
`MultiplicationExamples`; no prior mathematical proof file is edited. The
published stack #11–#15 was verified open/unmerged. `REVIEW_STACK.md` records
incremental bases, original heads, mathematical dependencies, and review focus.

- `lake build`: exit 0; final output includes `Built LinearMultiplication`,
  `Built MultiplicationExamples`, and `Build completed successfully.` No
  remaining warnings or errors.
- `lake env lean Audit.lean`: exit 0. All 182 audited declarations depend only
  on subsets of `propext`, `Classical.choice`, and `Quot.sound`. All eight new
  public general theorems and 13 example theorems are audited.
- General proofs cover join containment, the exact affine-product identity,
  the quadratic correction bound, rational product linearization, real
  four-corner products, linear multiplication enclosure, and all three
  partial-domain soundness obligations for multiplication.
- Examples check sloping square bounds, complementary slopes with hull
  `[0,1/4]` versus ordinary `[0,1]`, constant-factor exactness, sign-crossing
  uncertain operands (including a negative cross-product), and preservation
  of undefinedness under multiplication by zero.
- Finite coefficient computations use `decide +kernel`. All top-level Lean
  sources were scanned: no `sorry`, `admit`, `native_decide`, or axiom
  declarations. `git diff --check` passed.
- Only `formalization/lean` changes. Existing proofs, dependency and toolchain
  pins, native build/release files, and hosted CI remain unchanged.

Logs: `/workspace/lean-tools/linear-mul-build.log` and
`/workspace/lean-tools/linear-mul-audit.log`. `LINEAR_MULTIPLICATION.md` ties the
explicit product policy to Tupper §3.3.1, §3.3.22, and §3.3.25. The uniform
curvature correction and joins are proved sound, not optimal or always tighter
than ordinary intervals. Domain information remains semantic; no new FP
assumptions, continuity inference, generalized expression interpreter, division,
or implementation correctness is claimed. No blocker or substantive unresolved
design decision prevents reviewing this bounded milestone. No PR was merged.

## enforced axiom audit milestone (2026-11-06)

Started from `97c6ddaff3ed1ac800557bd83e9196cc02b80bd9` (PR #16), on
`feat/enforced-axiom-audit`. Earlier records report manual inspection of printed
axiom output; they did not provide build-time enforcement. This milestone adds
that enforcement without rewriting those records or changing proof statements.

- `AuditPolicy` uses Lean's transitive axiom collector and permits exactly
  `propext`, `Classical.choice`, and `Quot.sound`. The 182 named commands now
  fail on any other dependency. A namespace-wide check also passes for all
  391 imported theorem/axiom declarations in `GeneralizedIntervalArithmetic`.
- `Audit` is a default Lake target. `lake build` passed, including enforcement;
  `lake env lean Audit.lean` also passed as a fresh invocation.
- Eight independent-process integration controls passed via
  `python3 -m unittest discover -s tests -v`: axiom-free/allowlisted positives,
  placeholder-proof and transitive-custom-axiom negatives, unlisted namespace
  axiom/placeholder negatives, unknown-name and empty-namespace negatives.
  Invalid fixtures exist only in temporary directories, not imported modules.
- During development an overly broad scan of executable implementation
  declarations rejected a compiler-generated specialization whose dependencies
  included `Nat.cast._at.Rat.instOfNat._spec_1`. The final scope scans theorems
  and axiom declarations and their transitive dependencies, not unused compiler
  implementation artifacts. The allowlist was not expanded. One slow development
  audit was stopped before sharing dependency traversal across namespace roots.
- `git diff --check` passed. No mathematical proof, FP assumption, toolchain or
  dependency pin, native build/release file, or hosted CI was changed.

Logs: `/workspace/lean-tools/enforced-audit-build.log`,
`/workspace/lean-tools/enforced-audit.log`, and
`/workspace/lean-tools/enforced-audit-tests.log`. `AUDIT_POLICY.md` states coverage
and trust limits: unimported modules, other namespaces and unused/private roots
are not automatically audited. Definitions used by checked proofs are traversed.
The checker is tooling based on the pinned Lean implementation, not a new axiom
or a formal verification of that implementation. No remaining blocker; no merge.

## shared-parameter expression interpreter milestone (2026-11-06)

Started from `602ddb82de853b5854c78faff124706fa8a024b5` (PR #17), on
`feat/linear-expression-evaluator`. Adds `LinearEvaluator` and
`LinearEvaluatorExamples`, reusing `Expr`, `Value`, and the proved linear
operations. No old mathematical proof file or audit policy is changed.

- `lake build`: exit 0, including the enforced audit. Both new modules build
  without remaining warnings/errors. A fresh `lake env lean Audit.lean` also
  passes: 200 named landmarks and 417 imported theorem/axiom declarations in
  the project namespace obey the exact three-axiom allowlist.
- All five new general theorems and 13 example theorems have named audit entries;
  the namespace check additionally covers generated theorem declarations and
  transitive dependencies. The audit's eight independent-process controls
  passed in PR #17; unchanged audit policy/tests were not redundantly rerun here.
- `evalLinear_sound` proves enclosure against existing partial `Value` semantics.
  `evalLinear_defined` independently proves existence of an actual semantic value
  from success. Two bridge theorems establish the full partial-enclosure contract
  on `[0,1]` and retain an explicit parameter-domain restriction.
- Kernel-checked calculations establish exact cancellation, correlated sum
  cancellation, and the `[0,1/4]` complementary product enclosure. Further proofs
  supply semantic existence/enclosure and a restricted-domain contract.
- A defined `1/1` expression returns unsupported/unknown, with its value 1 proved
  separately. Zero times a division-by-zero expression also returns unsupported;
  the interpreter does not erase unsupported subexpressions algebraically.
- `git diff --check` passed. New proof sources contain no placeholder proof,
  declared axiom, or native proof shortcut. Dependency/toolchain pins, native
  build/release files, and hosted CI are unchanged.

Logs: `/workspace/lean-tools/linear-evaluator-build.log` and
`/workspace/lean-tools/linear-evaluator-audit.log`. `LINEAR_EVALUATOR.md` states
that this is an exact rational polynomial fragment with real semantics, not
linear division, automatic coordinate-domain inference, continuity tracking,
optimal range analysis, or machine implementation verification. Explicitly
restricted coordinate domains remain caller supplied. No additional FP
assumptions or new blocker. The audit and interpreter milestones are separate
reviewable PRs; no merge was performed.

## guarded linear reciprocal/division milestone (2026-11-06)

Started from `22817a358800c7dc65df3b4fc386d42a1a218621` (PR #18), on
`feat/guarded-linear-division`. Added standalone `LinearDivision` and
`DivisionExamples`; the interpreter and audit policy under independent review
are unchanged.

- `lake build` and fresh `lake env lean Audit.lean`: exit 0. Enforced audits
  passed for 218 named landmarks and 450 imported namespace theorem/axiom
  declarations. No warnings/errors remain.
- All six new public general theorems and 12 examples have named audit entries.
  Proofs cover guard success, nonzero denominators, reciprocal/quotient
  enclosure, and the three partial-domain contract obligations.
- Kernel coefficient controls cover positive/negative reciprocal bounds,
  numerator dependence retained in a quotient, exact constants, zero/spanning/
  touching-zero denominators, and zero numerator without guard bypass.
  Additional semantic controls distinguish failed guards from undefinedness
  and preserve punctured operand domains after successful numerical guarding.
- `git diff --check` passed. New source scans found no proof placeholders,
  declared axioms, or native proof shortcuts. Pins, native build/release files,
  hosted CI, old mathematical proofs, and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/linear-division-build.log` and
`/workspace/lean-tools/linear-division-audit.log`. `LINEAR_DIVISION.md` relates
this conservative constant-bound fallback to Tupper §2.9.4, §3.3.16, and §3.3.27.
Denominator dependence is forgotten for the reciprocal; the policy is sound,
not optimal. It does not infer or use domain predicates to bypass the whole-hull
zero guard and does not add division to expression interpretation. A separate
domain-local interpreter bridge addresses the independent review's domain-local
premise observation. No blocker or new substantive decision required; no merge.

## domain-local interpreter contract milestone (2026-11-06)

Started from `e8b4d033f1947f09c695d56def122b491b2e8f43` (PR #19), on
`feat/domain-local-evaluator`. Adds `DomainEvaluator` and
`DomainEvaluatorExamples` to address the independent review's observation about
#18's sufficient whole-range enclosure premise. Old theorems and interpreter
behavior are unchanged.

- `lake build` and fresh `lake env lean Audit.lean`: exit 0. Enforced checks
  passed for 231 named landmarks and 469 imported namespace theorem/axiom
  declarations. No remaining warnings or errors.
- Both new general theorems and all 11 example theorems have named audit entries.
  `evalLinear_relational_sound` proves all three domain-contract clauses from
  partial coordinate relations; `evalLinear_local_sound` requires function
  enclosure only on the explicitly supplied domain within `[0,1]`.
- A representative that is 7 at an excluded parameter and 0 elsewhere formally
  fails whole-range enclosure by the zero interval, yet satisfies the local
  bridge. This witnesses a real relaxation of the earlier premise.
- Other controls prove absence at an excluded coordinate parameter, existence
  inside the domain, and preservation of unknown domain information for an empty
  coordinate relation. No continuity or root-existence premise is inferred.
- `git diff --check` passed. New source scans found no placeholder proofs,
  declared axioms, or native proof shortcuts. Audit policy and its already-passed
  independent-process controls are unchanged. Pins, native build/release files,
  hosted CI, and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/domain-evaluator-build.log` and
`/workspace/lean-tools/domain-evaluator-audit.log`. `DOMAIN_EVALUATOR.md` relates
the semantic domain distinction to Tupper §2.11 and states the intentional strict
environment scope: both coordinate bindings must exist, rather than performing
minimal free-variable domain analysis. The interface is not automatic domain
inference or a new division interpreter. There is no unresolved design decision
or blocker for this bounded contract extension. No PR was merged.

## guarded arithmetic/interpreter integration milestone (2026-11-06)

Started from `d6355f047026cd93bbfdf2a67524c16bf21912cc` (PR #20), on
`feat/guarded-expression-evaluator`. The integration gap was that standalone
quotient bounds did not participate in expression evaluation. Added
`GuardedEvaluator` and `GuardedEvaluatorExamples`; no existing mathematical proof
module or audit policy was edited.

- Clean `lake build` and fresh `lake env lean Audit.lean`: exit 0. Enforced
  checks pass for 255 named landmarks and 512 imported namespace theorem/axiom
  declarations, under the unchanged three-axiom allowlist. No remaining warnings
  or errors in the final build.
- All five new public general theorems and 19 example theorems are named checks.
  Soundness and local definedness are proved separately; definedness constructs
  every denominator value and derives nonzero from the guard before using
  `Value.div`. Exact preservation of prior successful polynomial results is
  proved, followed by relational and domain-local contracts.
- Integration controls include nested reciprocals, retained numerator
  dependence, safe constant division, boundary and cancellation poles, and zero
  multiplication without bypassing a pole. A direct `Value` construction verifies
  a quotient independently of the interpreter's definedness theorem.
- A counterexample proves that success on the certified input model does not
  imply global definedness. A second semantic witness shows an inconclusive
  pole-touching box can still have defined interior values. Partial environment
  examples prove exclusion and existence at appropriate parameters.
- The eight independent-process audit controls were rerun and passed, including
  rejection of placeholder proofs and transitive custom axioms. These controls
  remain temporary fixtures, not project proof dependencies.
- `git diff --check` passed. New proof sources contain no placeholders, axiom
  declarations, or native proof shortcuts. Dependency/toolchain pins, native
  build/release files, hosted CI, and FP assumptions remain unchanged.

Logs: `/workspace/lean-tools/guarded-evaluator-build.log`,
`/workspace/lean-tools/guarded-evaluator-audit.log`, and
`/workspace/lean-tools/guarded-evaluator-audit-controls.log`.
`GUARDED_EVALUATOR.md` explicitly distinguishes polynomial global definedness
from guarded local definedness and records the strict two-coordinate environment,
separate unary relation, and whole-hull guard limits. Domain predicates do not
sharpen numerical guards; no completeness, continuity, root-existence, optimality,
or machine-correctness claim is made. No new decision requiring John or blocker
was identified. No merge was performed.

## piecewise domain selection milestone (2026-11-06)

Started from `df548a08a9f1118ab2edd5355877e378d324e5b1` (PR #21), on
`feat/piecewise-domain-selection`. Added `PiecewiseSelection` and
`PiecewiseExamples` as a bounded value/domain operator and compositional bridge;
existing interpreters, arithmetic proofs, and continuity/presence proofs are
unchanged.

- `lake build` and fresh `lake env lean Audit.lean`: exit 0, with no warnings or
  errors. Enforced allowlisting passes for 280 named landmarks and 558 imported
  namespace theorem/axiom declarations.
- All three new public general theorems and 22 example theorems have named audit
  entries. General proofs establish the strict rational threshold classifier,
  all three partial-domain selection obligations, and composition of successful
  guarded branch interpretations.
- Decision controls cover true, equality-false, lower-bound false, upper-bound
  unknown, and an interior threshold. Value bounds and decisions are computed
  with kernel reduction. The unknown-domain rule preserves possibility while
  requiring both branches for definite existence.
- Independent semantic controls prove a selected jump is enclosed, has opposite
  endpoint signs, has no zero, and is not continuous on `[0,1]`. The last result
  uses the pre-existing intermediate-value theorem as a contradiction argument;
  it is not a continuity assumption derived from the new selection contract.
- Separate controls establish existence with an undefined inactive branch,
  absence with an undefined active branch, unresolved partial-domain metadata,
  and the bridge from actual guarded interpreter outputs.
- `git diff --check` passed. New source scans found no placeholders, axiom
  declarations, or native proof shortcuts. The audit policy and its #21-validated
  independent-process controls are unchanged. Pins, native build/release files,
  hosted CI, and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/piecewise-build.log` and
`/workspace/lean-tools/piecewise-audit.log`. `PIECEWISE_SELECTION.md` relates the
bounded specialization to Tupper §2.9.2, §2.12, and §3.3.18. The guard predicate
is total; automatic partial guards, maximal-domain inference, a conditional Expr
constructor, and lazy evaluation of failing branches are not implemented.
The guarded-branch integration requires both branch interpretations to succeed;
the general semantic contract separately supports an empty-domain inactive
branch. No continuity certificate, root claim, or new FP assumption is added.
No blocker or decision requiring John; no merge performed.

## conditional expression tree milestone (2026-11-06)

Started from `91db4d70ba67e79708e7e2c1d206af71a64ba830` (PR #22), on
`feat/conditional-expression-trees`. Added `ConditionalEvaluator` and
`ConditionalExamples`; old Expr, evaluators, and selection contracts are unchanged.

- Full `lake build` and fresh `lake env lean Audit.lean`: exit 0, no warnings or
  errors. The unchanged allowlist passes 312 named checks and 607 imported
  namespace theorem/axiom declarations. All nine new general theorems and 23
  public example theorems have named checks.
- Proofs establish local enclosure and definedness, exact leaf compatibility,
  pointwise guard certificates, inactive-branch independence, and all three
  partial-coordinate contract obligations for the finite conditional tree.
- Kernel computations and independent semantic constructions cover certified
  choices skipping actual poles, equality choosing false, active poles,
  undefined guards with identical branches, and nested inactive bad guards.
- A reciprocal guard succeeds on certified inputs but has no semantic value
  outside them at its pole. An unresolved partial tree has a constructed value
  at one point and no value at another; interpreter failure is not undefinedness.
- An unresolved total jump gets joined bounds and is connected to the existing
  discontinuity result. A punctured coordinate environment retains exclusion
  and interior existence after successful selection.
- `git diff --check` passed. Both new proof sources contain no placeholders,
  axiom declarations, or native proof shortcuts. Audit policy and its previously
  validated independent-process controls, dependency/toolchain pins, native
  build/release files, hosted CI, and FP assumptions remain unchanged.

Logs: `/workspace/lean-tools/conditional-build.log` and
`/workspace/lean-tools/conditional-audit.log`. `CONDITIONAL_EVALUATOR.md` records
thesis links and scope: arithmetic guards/leaves, nested conditional branches,
local definedness, strict complete-coordinate environments, and no domain-based
numerical guard refinement. Unknown decisions still require both interpretations.
Inactive-branch independence concerns the Lean evaluator definition, not native
compiler/runtime costs. No continuity, root, maximal-domain, completeness, or FP
implementation claim is made. No blocker or decision requiring John; no merge.

## conditional arithmetic composition milestone (2026-11-06)

Started from `3adad1af5e7546842701bfc94ef1a5fe4ccf1361` (PR #23), on
`feat/conditional-arithmetic-composition`. Added ConditionalArithmetic and
ConditionalArithmeticExamples, leaving previous syntax and interpreters intact.

- Full `lake build` and fresh `lake env lean Audit.lean`: exit 0, no warnings or
  errors. The unchanged allowlist passes 340 named checks and 665 imported
  namespace theorem/axiom declarations. All nine new general theorems and 19
  public example theorems have named checks.
- Generic leaf-map and binary-distribution semantic equivalences are proved.
  Their explicit transformation premises are discharged for addition,
  subtraction, multiplication, and nonzero-guarded division by Value constructor
  proofs. Concrete exact value/domain preservation adds no unproved premise.
- Local enclosure, definedness, and relational domain contracts are transferred
  through that equivalence. Leaf compatibility with evalGuarded is exact.
- Kernel checks cover all four operations on certified conditional operands with
  inactive poles. Separate semantic proofs verify strict undefinedness for zero
  multiplication on either side and division by zero.
- Branchwise reciprocal evaluation of a sign-changing jump succeeds; a separate
  computation proves that joining the denominator first returns unknown.
  A direct semantic witness is constructed at every real coordinate.
- A correlated repeated-guard quotient has a directly constructed semantic value
  1/2 everywhere, yet evaluation is proved unknown. This exposes unresolved
  inconsistent paths and prevents a completeness claim.
- `git diff --check` passed. Both new proof sources were scanned for placeholders,
  axiom declarations, and native proof shortcuts; none occur. Audit policy and
  its previously validated negative controls, dependency/toolchain pins, native
  build/release files, hosted CI, and FP assumptions remain unchanged.

Logs: `/workspace/lean-tools/conditional-arithmetic-build.log` and
`/workspace/lean-tools/conditional-arithmetic-audit.log`.
CONDITIONAL_ARITHMETIC.md records the precise relation to the previously read
thesis syntax/partial-function/conditional-specialization material. Fresh web
retrieval of the two syntax/optimization pages failed with tool internal errors;
no new claim depends on that unavailable retrieval.

The representation distributes trees without sharing or path-condition
refinement. Conditional-valued guards, a full new surface AST, efficiency,
continuity, root existence, maximal domains, and FP implementation correctness
are outside scope. No implementation blocker or decision requiring John was
identified. No merge was performed.

## integrated assessment and verification (2026-11-06)

Started from #24 at `2f98daf614c14a44b5a32b7247ff13feae083605`, on
`chore/lean-integration-assessment`. This increment adds assessment and local
verification tooling, not another arithmetic operation or changed theorem API.

- GitHub metadata confirmed #11–#24 open, unmerged, and mergeable. Remote heads
  and bases match the local 14-commit linear chain from main `158074a`.
  The cumulative diff is confined to formalization/lean.
- Compiler dependency output confirms all 36 root modules are registered in
  Lake, default-built, and reachable from Audit. No existing omission was found.
- The original eight audit process controls were rerun independently: all passed
  (11.403s), including rejection of placeholders and transitive/custom axioms.
- The new `./check.sh` completed with exit 0: default Lake build, fresh standalone
  Audit invocation, and all 13 Python tests (36.541s for the test phase).
  Build/audit output contains no warnings or errors. Existing cumulative library
  totals remain 340 named checks and 665 namespace theorem/axiom declarations;
  the policy and proof libraries are unchanged.
- New project controls use Lean's `--deps`, test inventory/default-target/audit
  reachability, and verify synthetic omissions are rejected. Their scope is the
  current flat library layout; test fixtures are handled separately.
- `tests/Integration.lean` was also checked directly in a fresh Lean process:
  exit 0, no warnings/errors, 22 declarations in its own enforced namespace
  audit. It contains 14 public regression theorems and imports implementation
  modules rather than milestone example fixtures.
- Fresh instances link computed subdivision emptiness to absence, guarded
  quotient presence to an actual defined root, nested conditional arithmetic
  bounds to nonzero values and local definedness, and a restricted coordinate
  contract to boundary absence and interior existence. A pole remains unknown.
- `git diff --check` and proof-source scans passed. No placeholders or native
  proof shortcuts occur in the new Lean fixture. Intentionally invalid audit
  fixtures remain temporary subprocess inputs, never library dependencies.

Logs: `/workspace/lean-tools/consolidation-audit-controls.log`,
`/workspace/lean-tools/consolidation-integration.log`, and
`/workspace/lean-tools/consolidation-check.log`.

INTEGRATION_ASSESSMENT.md records the coverage matrix, semantic boundaries,
redundant abstractions, merge/retargeting risks, and prioritized recommendation:
review/consolidate first, then prove parameter restriction/reparameterization
and coverage before expanding conditional syntax. Thesis contents and relevant
linear/functional/domain/property/discontinuity/interval-set/continuity-testing
sections were successfully read afresh; no formula-image encoding was inferred.
This is source inspection and independently constructed regressions, not a claim
of independent human review or verification of the Lean implementation. No
blocking interface defect was found; executable domain analysis and generalized
continuity tracking remain gaps. No FP assumptions, dependency pins, native
build/release files, hosted CI, merges, or history rewrites were introduced.

## parameter restriction and supplied coverage (2026-11-06)

Started from #25 at `8f6a7b45a5056d986d96d099994fa9b30b811d2f`, on
`feat/parameter-restriction`. Added ParameterRestriction and its examples without
changing existing arithmetic, semantics, subdivision, or audit policy.

- `./check.sh`: exit 0. Full Lake build and fresh standalone Audit passed with
  no warnings/errors: 372 named checks and 728 imported namespace theorem/axiom
  declarations. All nine new general and 23 public example theorems are named.
- All 13 Python tests passed (46.175s): audit acceptance/rejection controls,
  inventory/default-build/audit reachability for all 38 root modules, negative
  coverage controls, and the independent end-to-end fixture.
- Exact affine composition, containment equivalence, cell surjectivity including
  zero width, all three domain-contract obligations, and guarded relational
  interpretation under transported coordinates are kernel checked.
- The supplied-cover transfer theorem is tested with the old lower/upper halves,
  reusing split_cover and split_boundary. No subdivision algorithm is copied.
- Kernel computations distinguish reciprocal success on [1/2,1] from unknown on
  the original range and on the zero-touching left half; a point cell gives the
  exact reciprocal. Actual local definedness follows from evaluator success.
- An explicit domain hole at the common midpoint stays absent from both cells;
  the right-cell interpreter's sound contract proves absence at its boundary and
  existence at an interior parameter. A point cell at the hole has no possible
  domain despite a numerically successful operation. Strict left-boundary guard
  uncertainty remains unknown. A positivity claim from cell interpretation is
  transferred to the entire original range only through proved coverage.
- `git diff --check` passed. New proof sources contain no placeholders, custom
  axioms, or native proof shortcuts. The allowlist, pins, native build/release,
  hosted CI, and FP assumptions remain unchanged.

Logs: `/workspace/lean-tools/parameter-core.log`,
`/workspace/lean-tools/parameter-examples.log`, and
`/workspace/lean-tools/parameter-check.log`.
PARAMETER_RESTRICTION.md gives the API, exact premises, and thesis relationship.
The relevant parameter-mapping/domain sections were read successfully via the
thesis contents links after direct page opens returned tool internal errors.
Closed rational cells and a proved supplied finite cover are explicit choices;
there is no cover inference, open-boundary treatment, interval-set evaluator,
continuity certificate, maximal-domain claim, or commuting-nonlinear-evaluation
claim. No semantic design blocker was encountered and no merge was performed.

## defined arithmetic continuity bridge (2026-11-06)

Started from #26 at `796cc60d733c0e287cd87cc013d51ea2cd00b200`, on
`feat/defined-arithmetic-continuity`. Added SemanticContinuity and its examples;
existing expressions, evaluator definitions, ordinary continuity proofs, and
parameter/domain contracts are unchanged.

- `./check.sh`: exit 0. Full build and fresh standalone Audit passed without
  warnings/errors: 389 named checks and 754 imported namespace theorem/axiom
  declarations. All five new general and 12 public example theorems are named.
- All 13 tests passed (39.431s), including axiom rejection controls, inventory/
  default-build/audit coverage for all 40 root modules, and the independent
  end-to-end fixture.
- The semantic theorem proves relative continuity for the current arithmetic
  Expr from continuous coordinates and actual definedness on the supplied set.
  Nonzero division premises are extracted from Value constructors and connected
  to the pre-existing canonical realValue through value_eq_realValue.
- Guarded evaluation supplies local definedness, and the restricted-cell
  corollary uses exact reparameterization plus the existing affine segment
  continuity theorem. No new continuity certificate data type is introduced.
- A dependency-sensitive quotient is unknown under ordinary interval evaluation
  but succeeds under the linear evaluator. Its new continuity/Value certificate
  combines with exact endpoint bounds and the existing IVT theorem to prove an
  actual partial-semantic root. No classifier implementation is altered.
- A reciprocal is certified continuous on the restricted right cell, while a
  separate proof rejects semantic definedness at original coordinate zero.
- A punctured reciprocal has directly constructed semantic values and relative
  continuity on its punctured domain, opposite endpoint signs, no defined zero
  anywhere, and no semantic value at the midpoint. Thus relative continuity
  cannot silently become the full-interval IVT premises.
- `git diff --check` and proof-source scans passed: no placeholders, new axioms,
  or native proof shortcuts. The audit policy, pins, native application build/
  release files, hosted CI, and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/semantic-continuity-core.log`,
`/workspace/lean-tools/semantic-continuity-examples.log`, and
`/workspace/lean-tools/semantic-continuity-check.log`.
SEMANTIC_CONTINUITY.md relates the bounded rule to freshly read thesis §2.12 and
§3.3.18 and states the limits: no arbitrary-relation or conditional continuity,
no cross-cell gluing, no automatic domain/property analyzer, and no assertion
that chosen coordinate representatives belong to a partial environment at its
holes. No semantic design blocker was encountered. No merge was performed.

## finite closed-cell continuity composition (2026-11-06)

Started from #27 at `58693da381567f2ce8f2b8f60fca720c724974c4`, on
`feat/closed-cell-continuity`. Added CellContinuity and its examples using the
existing ParameterCell, ParameterCover, semantic continuity, and IVT interfaces.

- `./check.sh`: exit 0. Full build and fresh standalone Audit passed without
  warnings/errors: 404 named checks and 790 imported namespace theorem/axiom
  declarations. All three new general and 12 public example theorems are named.
- All 13 tests passed (39.168s), including forbidden-axiom process controls,
  module inventory/default-build/audit reachability for all 42 root modules,
  negative coverage controls, and the independent integration fixture.
- Cell continuity equivalence handles positive-width affine inversion and the
  singleton case separately. Finite closed-union continuity reuses mathlib's
  ContinuousOn.union_isClosed; the common-function and agreement premises are
  explicit, including endpoints and every overlap.
- A rational expression's whole-range generalized evaluation is proved unknown,
  while both closed halves succeed. Existing local certificates yield global
  continuity via the new theorem and actual global Value witnesses via the old
  coverage pullback. The existing IVT theorem then yields a defined root.
- Negative controls prove that independently continuous constants with different
  boundary values admit no common agreeing representative; a geometric gap
  fails ParameterCover; and a semantic pole prevents full local Value
  certification despite geometric coverage. Point cells and shared-boundary
  values are explicitly exercised.
- `git diff --check` and new-source scans passed. No placeholders, custom axioms,
  or native proof shortcuts. Existing semantics, evaluators, coverage and
  subdivision definitions, axiom policy, pins, native build/release, hosted CI,
  and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/cell-continuity-core.log`,
`/workspace/lean-tools/cell-continuity-examples.log`, and
`/workspace/lean-tools/cell-continuity-check.log`.
CELL_CONTINUITY.md relates this bounded composition rule to the previously read
thesis property/continuity material and states its side conditions. No automatic
branch matching, cover construction, infinite closed-cover result, numerical
property analyzer, or maximal-domain claim is added. Continuity of a total
representative and actual partial-semantic definedness remain separate. No
blocking design uncertainty was encountered. No merge was performed.

## matching-threshold conditional continuity (2026-11-06)

Started from #28 at `6cfa21c15d6743275ea103b4bbc7860e290c36d3`, on
`feat/threshold-conditional-continuity`. Added ConditionalContinuity and examples,
reusing existing ConditionalValue and finite closed-cover composition.

- `./check.sh`: exit 0. Full build and fresh standalone Audit passed without
  warnings/errors: 419 named checks and 825 imported namespace theorem/axiom
  declarations. Both new general and all 13 public example theorems are named.
- All 13 tests passed (49.514s): axiom rejection controls, inventory/default-build/
  audit reachability for all 44 root modules, negative coverage controls, and the
  independent integration fixture.
- The rule explicitly requires an actual guard Value equal to the parameter,
  rational threshold bounds, continuous branch representatives on the closed
  sides, matching boundary values, and actual branch values only where active.
  Equality selects the false branch. The true branch need not have a value at
  the threshold if its supplied continuous extension matches the false branch.
- The removable-singularity conditional is proved continuous and defined
  everywhere on the unit range, while a separate proof rejects the true branch's
  boundary value. The existing interpreter is proved unknown on that same tree;
  no automatic continuity analysis is claimed.
- A matching nonconstant V-shaped representative is continuous. Unmatched jump,
  active boundary pole, and undefined guard controls preserve the required
  distinctions and reject missing semantic evidence.
- The requested #28 positive agreement-wrapper regression uses distinct local
  affine functions on cells overlapping over [1/4,3/4]. Full-cell algebraic
  identities, not endpoint samples, establish agreement with the common global
  function and feed the existing wrapper theorem. Distinctness is checked too.
- `git diff --check` and source scans passed: no placeholders, custom axioms, or
  native proof shortcuts. Existing evaluator/gluing interfaces, policy, pins,
  native build/release, hosted CI, and FP assumptions are unchanged.

Logs: `/workspace/lean-tools/conditional-continuity-core.log`,
`/workspace/lean-tools/conditional-continuity-examples.log`, and
`/workspace/lean-tools/conditional-continuity-check.log`.
CONDITIONAL_CONTINUITY.md records the sufficient rule and its relation to the
previously read thesis property/continuity framework. Guard equality, continuous
extensions, and boundary matching remain supplied proofs; arbitrary crossings,
external coordinate-environment membership, automatic limits/property analysis,
and maximal domains are not inferred. No design blocker was encountered and no
merge was performed.

## Finite linear covers (2026-11-06)

Based on #29 (`013c2c6`), branch `feat/finite-linear-covers`.

- Final `./check.sh` exited 0: full Lake build, standalone enforced audit, and
  all 13 Python integration/enforcement tests (43.787 seconds). No warnings or
  errors in the final log. The audit passed 440 named checks and 859 imported
  namespace theorem/axiom declarations; all 46 root modules are registered and
  reachable. The standard allowlist remains `propext`, `Classical.choice`, and
  `Quot.sound`.
- All seven public core theorems and fourteen public example theorems receive
  named audits. Kernel-checked concrete decisions compare separate versus
  joined reciprocal behavior and reject a zero component. Arithmetic evaluation
  feeds both constant and varying branch covers; separate witnesses establish
  actual values and nonzero-denominator reciprocal values for the varying case.
- Empty/nonempty controls demonstrate that `Covers` alone supplies no existence
  or continuity claim. Reciprocal traversal preserves every input component on
  success, and its semantic conclusion uses explicit partial quotient values.
- `git diff --check` and new-source placeholder/custom-axiom/native-shortcut
  scans passed. No dependencies, existing interpreter behavior, app build,
  hosted CI, or floating-point assumptions changed.

Final log: `/workspace/lean-tools/finite-cover-final-check.log`.
Focused example build: `/workspace/lean-tools/finite-cover-examples.log`.
The earlier `/workspace/lean-tools/finite-cover-check.log` is superseded: two
existence examples were added during that run, so its standalone audit found
stale compiled declarations. The final run rebuilt them and passed every check.
The thesis interval-set source was reread through its contents link after a
transient direct-page lookup error. No unresolved blocker or merge.

## Conditional cover/domain integration (2026-11-06)

Based on #30 (`f409ade`), branch `feat/conditional-cover-domains`.

- `./check.sh` exited 0: full Lake build, fresh standalone enforced audit, and
  all 13 Python integration/enforcement tests (41.704 seconds). No warnings or
  errors in the final log. All 48 root modules are registered and audit-reachable.
- Audit passed 468 named checks and 902 imported namespace theorem/axiom
  declarations. All eight public core and twenty public example theorems have
  named audits. The allowlist remains exactly `propext`, `Classical.choice`,
  and `Quot.sound`; neither enforcement nor its negative fixtures changed.
- The cover interpreter's success flag is proved equal to the scalar
  interpreter's for all trees and inputs. Actual-value enclosure is proved
  separately, and definedness reuses the existing theorem via that equivalence.
- The relational interpreter contract carries enclosure, possible definedness,
  and definite definedness. Guarded finite-cover reciprocation preserves all
  three with explicit nonzero evidence extracted from enclosing components.
- The jump regression composes interpretation, zero exclusion, reciprocation,
  and domain proofs. A punctured coordinate environment stays punctured, with
  definite reciprocal values on both sides. The expression itself is proved
  defined at the excluded environment parameter. Scalar reciprocation fails.
- Kernel-checked controls retain lazy true/equality-false choices, unresolved
  branch failure, undefined-guard failure, and zero-denominator rejection.
  Separate actual-value proofs demonstrate that unknown need not mean undefined.
  The discontinuity control retains the previously established jump theorem.
- `git diff --check` and new-source placeholder/custom-axiom/native-shortcut scans
  passed. No syntax, existing scalar evaluator, pins, app build/release, hosted
  CI, or FP assumptions changed. No merge or unresolved blocker.

Logs: `/workspace/lean-tools/conditional-cover-examples.log` and
`/workspace/lean-tools/conditional-cover-check.log`. Initial focused builds had
ordinary elaboration failures (explicit case equation, cast normalization and
pattern-variable naming), corrected before the successful focused and full
runs. CONDITIONAL_COVERS.md documents the conservative coordinate-domain
intersection, absence of continuity inference and unverified resource bounds.

## Domain-certified finite-cover presence (2026-11-06)

Based on #32 (`37e6dd5`), branch `feat/domain-certified-cover-presence`.

- Final `./check.sh` exited 0: Lake build, standalone enforced audit, and all
  13 Python integration/enforcement tests (50.502 seconds). No warnings/errors
  in the final log. All 50 root modules are registered and audit-reachable.
- Audit passed 484 named checks and 926 imported namespace theorem/axiom
  declarations. All three public core and thirteen public example theorems have
  named audits. The allowlist remains exactly `propext`, `Classical.choice`,
  and `Quot.sound`; no audit policy or negative fixture changes.
- Conditional-value uniqueness is proved from existing arithmetic semantics,
  including agreement of guard values. Finite-cover domain restriction retains
  both domain directions and the actual-value enclosure obligation.
- The presence theorem requires continuous representative agreement, definite
  membership over the whole unit path, and signs for every cover component at
  the endpoints. It extracts an actual relational zero after IVT, rather than
  inferring relation membership from a representative's zero.
- A two-slope conditional composes the existing threshold continuity theorem,
  actual conditional values, finite-cover evaluation, coordinate-domain soundness,
  semantic uniqueness, and rational sign checks into an actual-root certificate.
- Restricting the same relation to omit the unique zero retains the cover,
  representative, endpoint values and signs, but has no relational root. The
  missing whole-path definite-domain premise is explicitly refuted.
- `git diff --check` and placeholder/custom-axiom/native-shortcut scans passed.
  No existing evaluator, syntax, dependency pins, app build/release, hosted CI,
  or FP assumptions changed. No merge or unresolved blocker.

Final log: `/workspace/lean-tools/cover-presence-final-check.log`.
Focused successful build: `/workspace/lean-tools/cover-presence-examples.log`.
The earlier `cover-presence-check.log` predates the new audit registration and
is not evidence for auditing these new declarations; the complete check was
rerun after registration. Initial focused elaboration errors were corrected
before validation. COVER_PRESENCE.md records all supplied hypotheses, the
single-valued-representative restriction, and conservative sign conditions.

## Finite-cover inclusion and coalescing (2026-11-06)

Based on #33 (`c7264ff`), branch `feat/finite-cover-coalescing`.

- `./check.sh` exited 0: full Lake build, fresh standalone enforced audit, and
  all 13 Python integration/enforcement tests (45.077 seconds). No warnings or
  errors in the final log. All 52 root modules are registered and audit-reachable.
- Audit passed 514 named checks and 971 imported namespace theorem/axiom
  declarations. All fifteen public core and fifteen public example theorems
  receive named audits. The allowlist remains exactly `propext`,
  `Classical.choice`, and `Quot.sound`; enforcement and negative fixtures remain
  unchanged.
- Semantic cover inclusion transports both bare enclosure and the unchanged
  domain contract. Singleton soundness is proved equivalent to the existing
  scalar partial-enclosure interface.
- Coalescing includes every input represented value on the unit parameter range.
  Successful limit output has length at most the requested capacity and retains
  the same SoundOn contract. Positive capacities succeed; zero rejects nonempty
  covers as unknown, while empty covers remain empty.
- End-to-end conditional/limit composition preserves the coordinate-domain hole
  and definite-value witnesses. Strict range information loss is proved with a
  spurious zero and refuted reverse inclusion; reciprocal success becomes unknown
  after coalescing, without altering actual-value semantics.
- An independent three-component calculation checks sloping output coefficients
  and the all-or-one policy. The earlier two-slope conditional's actual-root
  certificate is re-established with the coalesced contract and endpoint signs.
- `git diff --check` and new-source placeholder/custom-axiom/native-shortcut scans
  passed. No interpreter default, expression syntax, pins, app build/release,
  hosted CI or FP assumptions changed. No merge or unresolved blocker.

Logs: `/workspace/lean-tools/cover-coalescing-examples.log` and
`/workspace/lean-tools/cover-coalescing-check.log`. A focused initial build's
unnecessary-simpa warning was corrected before the successful final runs.
COVER_COALESCING.md records the freshly reviewed thesis §2.13.1 motivation,
semantic-only inclusion relation, explicit size policy and precision tradeoff.
The proved bound concerns returned list length only, not time, peak memory,
intermediate covers or recursion. No resource-accounting claim is made.

## Finite-cover parameter restriction (2026-11-06)

Based on #34 (`7ba5b92`), branch `feat/finite-cover-restriction`.

- `./check.sh` exited 0: full Lake build, fresh standalone enforced audit, and
  all 13 Python integration/enforcement tests (44.703 seconds). No warnings or
  errors in the final log. All 54 root modules are registered and audit-reachable.
- Audit passed 540 named checks and 1,025 imported namespace theorem/axiom
  declarations. All five public core and twenty-one public example theorems
  receive named audits. The allowlist remains exactly `propext`,
  `Classical.choice`, and `Quot.sound`; no enforcement changes.
- Exact represented membership and component count are proved under componentwise
  reuse of LinearInterval.reparam. Inclusion and both domain directions transport
  through the existing cell map and pullDomain, with explicit local unit range.
- A bridge reuses the existing conditional cover evaluator on restricted
  coordinate enclosures and the same pulled-back partial coordinate relations.
  No second cell representation, subdivision policy or evaluator was introduced.
- An independent genuinely multivalued relation (t or 1-t) gives exact coefficient
  checks for restricting before versus after coalescing. A spurious represented
  value refutes reverse inclusion. Only the finer result passes the reciprocal
  guard; its domain contract and actual reciprocal existence are proved.
- Two distinct actual values explicitly refute a single representative agreeing
  with the relation, preventing blind application of #33's presence premise.
- A degenerate cell at a domain hole has no actual values despite nonempty
  numerical bounds. Fresh right-cell conditional evaluation selects one branch,
  while direct reparameterization retains two. The boundary hole remains absent
  and the interior is definitely defined.
- `git diff --check` and new-source placeholder/custom-axiom/native-shortcut scans
  passed. No existing evaluator behavior, syntax, pins, app build/release, hosted
  CI or FP assumptions changed. No merge or unresolved blocker.

Logs: `/workspace/lean-tools/cover-restriction-core.log`,
`/workspace/lean-tools/cover-restriction-examples.log`, and
`/workspace/lean-tools/cover-restriction-check.log`.
COVER_RESTRICTION.md relates the work to the freshly reviewed thesis linear
interval and interval-set sections and records the limits: no optimal operation
ordering, automatic cell search, domain discovery or multivalued presence rule.

## Independent cover-pipeline consolidation (2026-11-06)

Based on #35 (`a72069e`), branch `test/finite-cover-integration`.

- `./check.sh` exited 0: Lake build, fresh standalone audit, and all 14 Python
  integration/enforcement tests (51.286 seconds). The semantic test runs two
  separately audited Lean fixtures in fresh processes. No warnings/errors in
  the final run, including fixture output checked by the runner.
- Core coverage remains 540 named checks, 1,025 imported namespace theorem/axiom
  declarations, and 54 registered/audit-reachable root modules. No root proof
  module, named audit, Lake target, dependency pin or axiom policy changed.
- The new tests/CoverPipeline.lean imports only core APIs and AuditPolicy. A new
  variable-valued conditional, restricted cell, output limit and reciprocal
  compose to exact coefficients [4/11,4/9]. The semantic contract proves endpoint
  existence and zero exclusion while preserving an interior coordinate-domain
  hole. The expression is separately shown defined at that excluded coordinate.
- Kernel controls distinguish global limit-one unknown, global limit-two success,
  restricted limit-one success and zero-capacity unknown. No milestone example
  theorem supplies the fixture's expected results or its input-domain proofs.
- The harness now requires every persistent Lean fixture to be registered and
  elaborated freshly with its own namespace audit. Compiler dependency closure
  checks reject transitive `*Examples` imports under the current naming convention.
  The eight existing forbidden-axiom/allowlist controls remain unchanged.
- GitHub metadata confirmed all 24 GIA PRs #11–#35 (excluding unrelated #31) open
  and unmerged, with exact predecessor head/base matches. Local first-parent
  ancestry from `158074a` to `a72069e` agrees. REVIEW_STACK.md records a dated table;
  earlier validation and historical guidance are preserved.
- `git diff --check` and the new fixture's placeholder/custom-axiom/native-shortcut
  scan passed. No new mathematical interface, app build/release change, hosted
  CI, FP complication, merge, base edit, rebase or force push. No blocker.

Final log: `/workspace/lean-tools/cover-integration-check.log`.
The focused fixture log was diagnostic: a rational-normalization proof issue
and subsequent linter warning were corrected before the successful full run.
A local `main` ref was absent; ancestry was checked against the verified main
commit SHA instead. Independence means a fresh client of the same core APIs and
Lean kernel, not an independent implementation or proof checker. The updated
assessment records remaining mathematical gaps and recommends review-first
consolidation rather than a broad interface refactor.

## Fuelled supplied-cell certification (2026-11-07)

Based on #36 (`b63f1da`), branch `feat/fuelled-cell-certificates`.

- `./check.sh` exited 0: full Lake build, standalone enforced audit, and all
  14 Python integration/enforcement tests (57.778 seconds), including three
  fresh-process semantic fixtures. No warnings/errors in the final run.
- Audit passed 546 named checks and 1,042 imported namespace theorem/axiom
  declarations. All 55 root modules are registered and audit-reachable. All six
  public core theorems have named audits. The new independent fixture separately
  passed its namespace audit (33 theorem/axiom declarations in the focused run).
  The allowlist and negative enforcement controls remain unchanged.
- The executable checker reuses evalGuarded once per attempted cell and reports
  an instrumented call counter. It is proved at most fuel for every verdict;
  certification checks exactly the list length. Exhaustion and an enclosure
  failure return unknown, with early failure stopping further attempts.
- A separate ParameterCover proof connects listed-cell success to defined Expr
  values at every enclosed coordinate point. Existing arithmetic continuity
  derives the whole-path certificate from continuous enclosed coordinates.
- The fresh fixture checks a rational expression whose whole-interval enclosure
  is unknown: two half-cell calls certify it, and the derived continuity plus
  endpoint signs yield an actual root. Fuel one is unknown despite that root.
- A shared-boundary pole stops after one attempt despite a larger budget. A
  gapped list passes its local checks but is proved not to cover the unit range;
  an empty list likewise cannot supply the coverage premise. Actual midpoint
  undefinedness is proved independently of the checker verdict.
- `git diff --check` and placeholder/custom-axiom/native-shortcut scans passed.
  No evaluator duplication/refactor, syntax, dependency pin, application/release,
  hosted CI or FP assumption changes. No merge or unresolved blocker.

Logs: `/workspace/lean-tools/cell-certification-core.log`,
`/workspace/lean-tools/cell-certification-fixture.log`, and
`/workspace/lean-tools/cell-certification-check.log`.
Initial projection/cast elaboration issues were corrected before the successful
focused and full runs. CELL_CERTIFICATION.md specifies the exact modeled unit:
top-level evaluator attempts, not time, memory, rational bit complexity, or
preemption inside a call. Coverage, coordinate enclosure/continuity, and any
external partial-environment membership remain explicit obligations.

## Automatic supplied-cell coverage checking (2026-11-07)

Based on #37 (`df385da`), branch `feat/checked-cell-coverage`.

- `./check.sh` exited 0: full build, standalone enforced audit, and all 14 Python
  integration/enforcement tests (54.166 seconds), including three fresh semantic
  fixtures. No warnings/errors in the final run.
- Audit passed 551 named checks and 1,049 imported namespace theorem/axiom
  declarations. All 56 root modules are registered and audit-reachable. All five
  public core theorems have named audits. The expanded CellCertificates fixture
  separately passed its namespace audit (62 declarations in the focused run).
  Axiom allowlisting and negative enforcement controls are unchanged.
- The executable rational endpoint scan is proved to imply ParameterCover. Its
  frontier uses max, so nested cells cannot move the covered endpoint backwards.
  Closed shared boundaries and overlapping chains are included.
- The combined checker validates geometry before calling the existing checkCells
  function. Successful definedness/continuity consumers no longer need a manual
  coverage proof. The same evaluator-attempt counter bound is preserved.
- The independent actual-root proof now uses the combined automatic path, while
  retaining the original supplied-coverage checks for comparison. Gapped and
  empty lists return unknown before evaluation; poles and fuel exhaustion retain
  the expected unknown reports.
- A valid reversed half-cell cover is proved to be a cover yet returns unknown,
  exposing deliberate order sensitivity. A nested-overlap chain is accepted and
  converted to a coverage proof. A redundant cell can still exhaust arithmetic
  fuel, since the entire supplied list is checked after geometric acceptance.
- `git diff --check` and placeholder/custom-axiom/native-shortcut scans passed.
  No evaluator/subdivision rewrite, FP assumptions, pins, application/release,
  hosted CI, merges or unresolved blockers.

Logs: `/workspace/lean-tools/cell-coverage-core.log`,
`/workspace/lean-tools/cell-coverage-fixture.log`, and
`/workspace/lean-tools/cell-coverage-check.log`.
The reversed-list membership proof was corrected before successful validation.
CELL_CERTIFICATION.md documents the new front end and retained limitations:
geometric comparisons are not metered by evaluator fuel; list recognition is
conservative and order-sensitive; coordinate continuity/enclosure and external
partial-environment membership are not automatically inferred.

## Adaptive cell certificates — 2026-11-07

Branch feat/adaptive-cell-certificates, based on #38 at 0a8582f. Pinned
Lean 4.19.0 and unchanged mathlib revision. `./check.sh` completed with exit 0:
full build, standalone enforced audit, 559 named audits, namespace scan of
1,071 theorem/axiom declarations, all 57 root modules registered and reachable,
and all 14 enforcement/integration tests passed (60.150s for the Python suite).
All three fresh semantic fixtures passed; CellCertificates independently
elaborated and audited 77 declarations using core imports only. The log is
/workspace/lean-tools/adaptive-cell-check.log. No warnings or errors appeared.

All eight new public core theorems have named allowlist audits; dependencies
remain restricted to propext, Classical.choice and Quot.sound. No placeholder,
custom axiom or native_decide occurs in the new core or updated fixture.
`git diff --check` passed. The initial targeted build exposed one missing natural
number inequality proof; adding omega resolved it before this full run.

Kernel-computed controls confirm a two-cell plan with three planning calls and
five total certification calls, retained unresolved leaves, separate depth/fuel
exhaustion, and early success without refinement. The actual-root proof now uses
generated cells. A semantic midpoint-hole theorem rules out pole certification
for every depth/fuel pair. No time/memory bound, completeness, FP implementation
correctness, external domain membership or conditional continuity is claimed.

## Finite-cover products — 2026-11-07

Branch feat/finite-cover-products, based on #39 at ddd65eb. Pinned Lean 4.19.0
and unchanged mathlib revision. Full `./check.sh` passed with exit 0: build,
standalone enforced audit, 563 named audits, 1,078 namespace theorem/axiom
declarations, all 58 root modules registered and reachable, and all 14
enforcement/integration tests (63.727s for the Python suite). All three fresh
semantic fixtures passed, including their namespace audits and core-only
dependency checks. Log: /workspace/lean-tools/cover-products-check.log.
No warnings or errors occurred in the final full run.

All four new core theorems have named audits with the unchanged allowlist
(propext, Classical.choice, Quot.sound). Source scans found no sorry, admit,
custom axiom or native_decide in the new core or changed fixture. The initial
fixture check exposed an extra tactic after a solved goal and an omitted
curvature unfolding; both were corrected before full validation. Its enforced
namespace audit rejected the incomplete proof via sorryAx during that check.

The independent client composes conditional interpretation, parameter restriction,
guarded reciprocal, multiplication and coalescing. It preserves the actual
midpoint hole, excludes zero and proves an actual product of one at an endpoint.
Multivalued controls compute four pairs, prove mixed products exist, reject a
zipped-pair enclosure, and distinguish independent choice from correlated square
semantics. `git diff --check` passed. No new FP assumptions, dependencies,
application/build/CI changes or merges.

## Shared-witness squares — 2026-11-07

Branch feat/shared-witness-squares, based on #40 at 3b21095. Pinned Lean 4.19.0
and unchanged mathlib revision. `./check.sh` exited 0: full build, standalone
enforced audit, 569 named checks, 1,085 namespace theorem/axiom declarations,
all 58 root modules covered, and all 14 enforcement/integration tests passed
(59.001s for the Python suite). All three fresh semantic fixtures passed with
namespace and core-only dependency checks. The expanded CoverPipeline fixture
also passed its focused audit of 71 declarations. Final log:
/workspace/lean-tools/shared-square-check.log. No warnings or errors.

All six added core theorems have named audits under the unchanged
propext/Classical.choice/Quot.sound allowlist. Source scans found no sorry,
admit, custom axiom or native_decide in the changed core/fixture. No new module,
evaluator, dependency or audit-policy change. `git diff --check` passed.

Checks include preserved partial-domain holes and endpoint existence through
conditional restriction, square and reciprocal; exact multivalued ±1 square
semantics; computed square bounds; rejection of square as an independent-product
replacement; and late-coalescing reciprocal success versus early-coalescing
unknown despite actual squares of one. No general witness-correlation inference,
optimal within-component square bounds, runtime/memory guarantee, FP assumption
change, application changes or merge is claimed.

## Threshold-local certificates — 2026-11-07

Branch feat/threshold-local-certificates, based on #41 at 316364c. Pinned
Lean 4.19.0 and unchanged mathlib revision. Full `./check.sh` exited 0: build,
standalone enforced audit, 573 named checks, 1,095 namespace theorem/axiom
declarations, all 59 root modules registered and reachable, and all 14
enforcement/integration tests (66.559s for the Python suite). Four registered
fresh semantic fixtures passed their namespace audits and core-only dependency
checks. Final log: /workspace/lean-tools/threshold-check.log. No warnings/errors.

All four public core theorems have named audits; private cell-transfer lemmas
are included transitively. The allowlist remains propext, Classical.choice and
Quot.sound. Source scans found no sorry, admit, custom axiom or native_decide in
the new core/fixture. The initial core needed an explicit ExpressionContinuity
import for value uniqueness; the result-equality fixture needed Option.some_get
rewrites instead of a nonexistent decidable equality for cover lists. These were
resolved before full validation. `git diff --check` passed.

Specification was checked against actual ConditionalValue constructors and the
existing local-parameter containment equivalence. Independent direct semantic
proofs accompany the new certificate clients for the discontinuous reciprocal
example. Controls cover global unknown/local success, zero exclusion despite
opposite endpoint signs, equality enclosed on the right, actual boundary-pole
undefinedness, conservative rejection of an inactive boundary pole, undefined
guards despite successful branch checks, degenerate endpoint cells, and a
counterexample to flattening local affine parameters.

No continuity, automatic guard identity, open-cell arithmetic, full domain
inference, external partial-environment membership, runtime bound or FP
implementation correctness is claimed. No application build/CI changes or merges.

## Finite-cover boundedness and inactive poles — 2026-11-07

Branch proof/finite-cover-boundedness, based on #42 at ed5a624. Pinned
Lean 4.19.0 and unchanged mathlib revision. Full `./check.sh` exited 0: rebuild,
standalone enforced audit, 576 named checks, 1,098 namespace theorem/axiom
declarations, all 59 root modules covered, and all 14 enforcement/integration
tests passed (68.966s for the Python suite), including four fresh core-only
semantic fixtures. The expanded ThresholdCertificates fixture also passed a
focused audit of 50 declarations. Final log:
/workspace/lean-tools/finite-bounds-check.log. No warnings/errors in the full run.

All three general boundedness theorems have named audits under the unchanged
propext/Classical.choice/Quot.sound allowlist. No new module, definition,
evaluator behavior, dependency or audit policy was introduced. Source scans
found no sorry, admit, custom axiom or native_decide in the changed core/fixture.
An initial removable-singularity proof needed an explicit div_self rewrite to
preserve its nonzero premise before simplification; the corrected fixture passed
both focused and full checks. `git diff --check` passed.

The independent fixture constructs actual values below every real lower bound
strictly inside the active branch and derives impossibility of any finite affine
cover globally and in the left cell's local parameter. It also constructs a
finite exact-one cover for a bounded removable-singularity example that the
current checker cannot certify. Actual Value.div witnesses retain explicit
nonzero proofs; no value is assigned to division by zero at the inactive boundary.
No FP assumptions, range-representation changes, application changes or merges.

## Executable domain queries (2026-11-07)

Based directly on main `8ce2199f6d2d72c0c47269d02b8e1f1aa8cde7f0`, without #44 or
#45 in this branch. Full `./check.sh` passed: Lean build, standalone enforced
axiom audit, 581 named checks, 1,103 imported namespace theorem/axiom declarations,
60 registered root modules, and all 14 Python enforcement/integration tests
across five fresh core-only semantic fixtures. The focused DomainQueries fixture
passed with 21 audited declarations and no warnings. Log:
`/workspace/lean-tools/domain-queries-check.log`.

An additional scratch copy of the fresh client evaluated the seven rational
queries with `#eval`, yielding `[no, yes, no, no, yes, yes, no]`, matching the
separate kernel-reduced theorem. This evaluation is not a proof shortcut.
Log: `/workspace/lean-tools/domain-query-compat/run.log`.

A separate, non-default compatibility check rebuilt `NonzeroDomains.lean` from
#45's exact head `9fb779e8843c317b30bdcca5097949c98083d43b` into
`/workspace/lean-tools/domain-query-compat/NonzeroDomains.olean`. With that path
prepended to `LEAN_PATH` inside `lake env`, `Compatibility.lean` elaborated and
audited two generic composition theorems: #45's quotient certificates supply
the new query wrappers' existence and exclusion premises. Both require supplied
membership decisions; neither requires finite quotient range bounds. This
one-off compatibility test does not import #45 into the committed build or
claim executable inference for its arbitrary real predicates. Source and log:
`/workspace/lean-tools/domain-query-compat/Compatibility.lean` and `check.log`.

All five public core theorems have named audits. Allowlist unchanged:
`propext`, `Classical.choice`, `Quot.sound`. No added placeholders, custom axioms,
or native proof shortcuts. `git diff --check` passed. No FP, app/release,
dependency, hosted CI, or merge changes.

## Automatic outer-quotient domains (2026-11-07)

Based on #46 head `5af426f12b2dd6686524479633a2bc178332125f`, with the unchanged
`NonzeroDomains.lean` prerequisite from #45 head
`9fb779e8843c317b30bdcca5097949c98083d43b`. Its blob hash was checked equal:
`030d95d3233f7bdb680612a2cad8c04c8c2f5274`. Neither PR was merged or modified.

Full `./check.sh` passed: Lean build, standalone enforced audit, 589 named
checks, 1,130 imported namespace theorem/axiom declarations, 62 root modules,
and all 14 Python enforcement/integration tests across six fresh core-only
semantic fixtures. Focused `tests/QuotientDomains.lean` passed with 44 audited
declarations. No warnings or errors in the completed full run. Log:
`/workspace/lean-tools/quotient-domains-check.log`.

The fixture proves exact inferred definite membership for the reciprocal at
all rational parameters and independently proves the same semantic definedness
set. It also covers an external hole, an actual pole, cancellation at zero,
collapsed zero denominator bounds, nested analysis failure with both actual
existence and absence, unsupported syntax, and loose crossing-zero bounds with
both defined/undefined concrete instances. A scratch `#eval` run produced the
same direct/nested/loose query results as the separately kernel-checked theorems:
`/workspace/lean-tools/quotient-domains/run.log`. No native proof shortcut is used.

All five new public core theorems and the three reused #45 theorems have named
audits. Unchanged `propext`, `Classical.choice`, `Quot.sound` allowlist; no added
placeholders or custom axioms. `git diff --check` passed. No FP assumptions,
application/release code, dependency pins, hosted CI, or merges changed.

## Recursive exact-point domain inference (2026-11-07)

Based on #47 head `00d1a4914e816da96ccee9449b05610602194556`. Full `./check.sh`
passed: Lean build, standalone enforced audit, 594 named checks, 1,137 imported
namespace theorem/axiom declarations, 63 root modules, and all 14 Python
enforcement/integration tests across seven fresh core-only semantic fixtures.
The focused PointDomains fixture passed with 34 audited declarations. No
warnings or errors occurred in the completed full run. Log:
`/workspace/lean-tools/point-domains-check.log`.

The new core proves successful evaluation supplies a value with a sound backend,
and proves completeness only for exact-backend rational singleton inputs. The
fresh fixture independently proves double-reciprocal partial semantics and its
exact inferred rational domain. Controls retain external holes and uncertainty,
strict zero-times-undefined and cancellation holes, the earlier interval
analyzer's unknown result, wide-interval failure despite a defined value, and a
sound declining backend failing even at singleton inputs. A scratch `#eval` run
matched the separate kernel-reduced query proofs:
`/workspace/lean-tools/point-domains/run.log`.

All five new public core theorems have named audits. Unchanged allowlist:
`propext`, `Classical.choice`, `Quot.sound`; no placeholders, custom axioms or
native proof shortcuts. `git diff --check` passed. No new evaluator, FP
assumptions, dependency pins, application/release changes, hosted CI or merges.

## Uncertain-input recursive-domain feasibility (2026-11-07)

Based on #48 head `404271d5b6e19c2df89825e4446afb5671c28548`. No production Lean
module or public mathematical API changes. The new fresh core-only fixture
`tests/UncertainDomains.lean` elaborated and passed its namespace audit of 28
declarations without warnings. Full `./check.sh` passed: build, standalone
enforced audit, unchanged 594 named checks and 1,137 imported namespace
theorem/axiom declarations, 63 root modules, and all 14 Python tests in 79.122s
across eight fresh semantic fixtures. Log:
`/workspace/lean-tools/uncertain-domain-feasibility-check.log`.

The fixture proves exact projected child-value relations with sound partial
enclosures, valid independent-witness addition, absence of a shared-input sum,
and the impossibility of reinterpreting the independent enclosure as an AST
certificate. A positive uniform-child composition theorem states sufficient
conditions. Midpoint and external-hole controls rule out an unsupported witness.
An explicit unbounded uncertain-input reciprocal relation is shown not to admit
any finite affine cover using the existing boundedness theorem. Current guarded
analysis remains unknown, verified by kernel reduction.

The unchanged allowlist is `propext`, `Classical.choice`, `Quot.sound`. No new
axioms, placeholders, native proof shortcuts, FP assumptions, dependencies,
application/release changes, hosted CI or merges. `git diff --check` passed.

## Shared-environment optional-range prototype (2026-11-07)

Based on #49 head `a68996dfac7b4036d674e9d4327039221199e76f`. The representation
experiment is confined to `tests/OptionalRangePrototype.lean`; no production
module imports it. Focused elaboration passed with 23 audited declarations.
Full `./check.sh` passed: build, standalone enforced audit, unchanged 594 named
checks and 1,137 imported namespace theorem/axiom declarations, 63 root modules,
and all 14 Python tests in 86.330s across nine fresh core-only fixtures. No
warnings/errors. Log: `/workspace/lean-tools/optional-range-prototype-check.log`.

Proofs cover faithful embedding of the existing contract, sound range forgetting,
addition with known or unavailable ranges, exact shared-environment expression
composition, reciprocal partial-semantic equivalence, known existence without a
range, exclusion at a pole, disjoint child domains, and inconclusive domains
supporting both empty and nonempty relations. This is semantic validation, not
an executable constraint solver or production API adoption.

Unchanged `propext`, `Classical.choice`, `Quot.sound` allowlist. No placeholders,
custom axioms, native proof shortcuts, FP assumptions, dependency pins,
application/release changes, hosted CI or merges. `git diff --check` passed.

## Shared-environment affine domain guards (2026-11-07)

Based on #50 head `ee23e8e49965bd474237806f55a9327467ed9de0`, verified still open
and unchanged before publication. Full `./check.sh` passed: Lean build,
standalone enforced audit, 602 named checks, 1,159 imported namespace
theorem/axiom declarations, 64 root modules, and all 14 Python tests in 92.811s
across ten fresh core-only fixtures. Focused AffineDomainGuards fixture: 25
audited declarations. No warnings/errors in the completed run. Log:
`/workspace/lean-tools/affine-domain-guards-check.log`.

The core proves exact definedness for the generated reciprocal-sum family over
all real shared environments, append/conjunction correspondence, rational/real
guard equivalence and both external-domain semantic directions. Independent
controls revisit disjoint witnesses and an excluded valid midpoint, establish
a two-coordinate real domain and a concrete Value, exercise both query wrappers,
and check uncertainty, empty/duplicate lists and a zero denominator. Separate
`#eval` runs matched the kernel-reduced query proofs:
`/workspace/lean-tools/affine-domain-guards/run.log`.

All eight new public core theorems have named audits. Unchanged allowlist:
`propext`, `Classical.choice`, `Quot.sound`. No placeholders, custom axioms or
native proof shortcuts. `git diff --check` passed. No existing API migration,
range assertions, FP assumptions, dependency pins, application/release changes,
hosted CI or merges.

## Affine segment-domain integration (2026-11-07)

Branch `feat/affine-segment-domains`, based on #51 at
`c385d0e08284c82429eca53beedde64edd2efdaf`. Pinned Lean 4.19.0 and mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` unchanged.

- Focused `lake build AffineSegmentDomains` and fresh
  `lake env lean tests/AffineSegmentDomains.lean` passed; 25 fixture declarations
  passed its namespace audit.
- `./check.sh` exited 0: full build, standalone audit, 607 named checks,
  1,164 namespace theorem/axiom declarations, 65 registered root modules,
  and 14 Python tests in 91.848 seconds. All 11 independent semantic fixtures
  ran in fresh processes. Negative controls reject sorry/custom axioms and
  missing audit coverage. No warnings or errors in the completed log.
- Log: `/workspace/lean-tools/affine-segment-domains-check.log`.
- Separate runtime evaluation in `/workspace/lean-tools/affine-segment-run.lean`
  returned `(unknown, present, unknown)` for the old safe-path example, the new
  domain-aware certificate, and a sign change across a pole respectively.
- All five public theorems are named in Audit.lean. The axiom allowlist remains
  `propext`, `Classical.choice`, `Quot.sound`; no new axioms or native proof shortcuts.
- 55 local Markdown file/heading links in the four edited guides checked,
  with no failures. `git diff --check` passed.

Controls include an independently constructed actual root, an actual off-path
pole, a reciprocal that changes sign but has no zero, endpoint poles, rejected
out-of-box endpoints, backend failure, and an external restriction that removes
zeros. The checker does not claim presence inside arbitrary external domains.
README now supplies navigation, conceptual reading order, and an explicit
merged/under-review distinction. Historical receipts were preserved. No app,
release, CI, FP assumption, dependency pin or existing API changes; no merges.

## Thesis concordance documentation (2026-11-07)

Branch `docs/thesis-concordance`, based on #52 at
`9efa154bd09e8a9a2198974da6aaf1e37102746c`. Documentation only; the preceding
milestone's mathematical sources and pinned dependencies are unchanged.

The author's HTML contents and the specifically linked source sections were
read against the current Lean declarations. The PDF text extraction was garbled;
this limitation is recorded in the concordance, with no invented theorem-number
or full-formula correspondence. Local validation checked 104 file/heading links
in README and THESIS_CONCORDANCE with no failures. A generated scratch Lean file
imported the built Audit environment and resolved all 38 cited snake-case
project theorem names with `#check`; it exited 0. Logs:
`/workspace/lean-tools/concordance-declarations.lean` and
`/workspace/lean-tools/concordance-declarations.log`.

The existing full Lean build/audit was not rerun for unchanged proofs; see the
preceding exact validation receipt. `git diff --check` passed. No API, FP
assumption, application, dependency, CI or merge changes. README preserves the
same front door and now acknowledges the singleton completeness exception.

Follow-up within the concordance milestone: added a chapter-ordered roadmap
comparing current hypotheses/conclusions, reusable dependencies, and missing
source-comparison obligations. Rechecked the same 104 local links and the
expanded 41 theorem references; the scratch Lean check again exited 0. Exact
formula comparison remains blocked: web GIF retrieval is unsupported, Chromium
reported DNS failure, and the inherited-proxy request to
`https://www.dgp.toronto.edu/~mooncake/thesis/img408.gif` returned CONNECT HTTP 403.
No image was downloaded, no denied operation retried, and no proof-equivalence
claim or mathematical change was introduced to work around that limitation.

PDF screenshot follow-up (2026-11-07): the authorized web tool opened the official
PDF as 173 pages. Screenshot calls using the returned PDF reference for zero-based
pages 0 and 80 succeeded at the tool layer, but this execution wrapper returned
only a 223-character citation string, without any image content/bytes. No visual
formula inspection was possible from that response. The current concordance now
distinguishes this delivery limitation from source availability. No denied GIF
request was retried, no source equivalence upgraded, and no Lean source changed.

## Restricted segment-domain completeness (2026-11-07)

Branch `feat/affine-segment-domain-completeness`, based on #53 at
`ba976a57f4060352efa1c1d0f283e2e8438e186e`. Pinned toolchain and dependencies
unchanged. Focused `lake build AffineSegmentDomains` and the fresh
`tests/AffineSegmentDomains.lean` check passed; its namespace audit now covers
35 declarations, including generated proof auxiliaries.

`./check.sh` exited 0: full build, standalone audit with 609 named checks and
1,169 namespace declarations, and all 14 Python tests in 120.036 seconds.
All 11 semantic fixtures ran freshly; the same 65 root modules are registered.
Completed log: `/workspace/lean-tools/affine-segment-completeness-check.log`.
No warnings or errors. Both new public theorems have named audits, including
transitive dependencies on the private intermediate-value helper. The existing
`propext`, `Classical.choice`, `Quot.sound` allowlist is unchanged.

New controls cover an actual hole derived from the converse, valid and invalid
degenerate segments, the empty guard family, a segment with both a hole and an
actual zero, and a safe segment whose numerical presence check remains unknown.
110 local links/headings in edited guides passed; `git diff --check` passed.
No executable definition, existing API contract, FP assumption, app/release,
dependency or CI changes, and no merges. This is an independently specified
project result; no uninspected thesis equation correspondence is claimed.
No denied PDF/GIF access was retried during this milestone.

## External-domain presence bridge (2026-11-07)

Branch `feat/affine-presence-domain-bridge`, based on #54 at
`8739adff1b4fd8169c03cc1634017d3fee88555c`. Pinned Lean/mathlib unchanged.
Focused module build and the fresh AffineSegmentDomains fixture passed; the
fixture namespace now audits 50 declarations, including generated auxiliaries.

`./check.sh` exited 0: full build, standalone audit with 613 named checks and
1,173 namespace declarations, and 14 Python tests in 95.097 seconds. All 11
semantic fixtures ran freshly; the same 65 root modules are registered. No
warnings or errors. Log:
`/workspace/lean-tools/affine-presence-domain-bridge-check.log`.
The four added public theorems have named audits; the prior presence theorem
retains its statement and named audit. The axiom allowlist is unchanged.

Positive controls establish quadrant path inclusion, restricted definedness and
an actual restricted root. Negative controls prove that a domain admitting both
endpoints can exclude all zeros and fail whole-path inclusion. Restricted absence
is checked for an arbitrary predicate. 112 local file/heading links in README,
THESIS_CONCORDANCE, GENERALIZED_INTERVALS and REVIEW_STACK passed, as did
`git diff --check`. No executable definitions, previous theorem contracts, FP
assumptions, app/release, dependency or hosted CI changes; no merges. Denied
source downloads were not retried and exact-thesis caveats remain in force.

## Constructive affine external-region checks (2026-11-07)

Branch `feat/affine-external-domain-checks`, based on #55 at
`e7c60ee7fd295ebe4630ff44bee400b0edced30a`. Pinned dependencies unchanged.
Focused module build and fresh AffineRegions fixture passed; its namespace audit
covers 35 declarations, including generated auxiliaries.

`./check.sh` exited 0: full build, standalone audit with 618 named checks and
1,183 namespace declarations, and all 14 Python tests in 109.621 seconds. The
66 root modules and 12 fresh semantic fixtures pass integration coverage.
No warnings or errors. Log: `/workspace/lean-tools/affine-regions-check.log`.
Five public theorems have named transitive audits; axiom allowlist unchanged.

Controls include a computed region certificate feeding actual root existence,
independent interpretation of the constraints, closed boundary contact, mixed
membership, uniform exclusion, degenerate paths, empty/zero constraints,
an inconsistent conjunction conservatively returning unknown, and an excluded
path coexisting with a genuine root elsewhere in the same box. Additional
external holes cannot be inferred from the constraint list.

Separate runtime evaluation matched the kernel proofs with
`(yes, no, unknown, unknown)`; files:
`/workspace/lean-tools/affine-regions-run.lean` and
`/workspace/lean-tools/affine-regions-run.log`. 117 local links/headings across
five updated guides passed; `git diff --check` passed. No prior API migration,
FP assumptions, app/release, dependency or hosted CI changes; no merges or denied
source-access retries. This is a restricted project integration, not a claimed
exact formalization of an uninspected thesis formula.

## Finite affine-region segment search (2026-11-07)

Branch `feat/affine-region-segment-search`, based on #56 at
`ad579edf1a378a6dde1264770cca6f1373ba99cc`. Dependencies unchanged. Focused
AffineRegionSearch build and its independent fresh fixture passed; the fixture
audits 34 declarations including generated auxiliaries.

`./check.sh` exited 0: full build, standalone audit with 625 named checks and
1,194 namespace declarations, and 14 Python tests in 102.692 seconds. All 67
root modules and 13 fresh semantic fixtures pass integration coverage. No
warnings or errors. Log: `/workspace/lean-tools/affine-region-search-check.log`.
Seven public theorems have named audits; the axiom allowlist is unchanged.

Independent controls include automatic restricted presence, first-match
membership, reverse sign orientation, directly constructed real roots, an
incomplete automatic policy recovered by a supplied candidate, empty search,
backend failure, an inadmissible center for a pole-free constant expression,
path exclusion that cannot justify box absence, and genuine arithmetic emptiness.
Separate runtime checks returned `(present, unknown, present, empty)` as proved;
see `/workspace/lean-tools/affine-region-search-run.lean` and its `.log`.
118 local links/headings across the five updated guides passed after the README
entry-point update. `git diff --check` passed.

The candidate type, eight-segment policy, List.find? implementation and ResultSound
contract are reused. No previous API migration, new FP assumptions, app/release,
dependency or CI changes, merges, or denied-source retries. Exact-thesis caveats
remain explicit; finite certificate completeness is not root-search completeness.

## Affine-region bounded subdivision (2026-11-07)

Branch `feat/affine-region-subdivision`, based on #57 at
`7b375e95ab5ff311f2c87759d78e9ac79b33194e`. Pinned dependencies unchanged.
Focused AffineRegionSubdivision build and fresh fixture passed; the fixture
audits 29 declarations including generated auxiliaries.

`./check.sh` exited 0: full build, standalone audit with 632 named checks and
1,201 namespace declarations, and 14 Python tests in 112.035 seconds. All 68
root modules and 14 fresh semantic fixtures pass integration coverage, including
the prior ordinary subdivision examples. No warnings or errors. Log:
`/workspace/lean-tools/affine-region-subdivision-check.log`. Seven new public
theorems have named audits. The unchanged allowlist is `propext`,
`Classical.choice`, and `Quot.sound`; rejection controls for sorry/custom axioms
pass. 119 local links/headings across the five updated guides and
`git diff --check` pass.

Kernel-computed controls prove depth zero/one unknown and depth two present for
`1/x + 1/y` on the wide box restricted by `x ≤ -1` and `y ≥ 1`. A separate proof
constructs the actual root `(-1,1)` without classifier soundness. Other controls
cover declined backends, an infeasible region that stays unknown, arithmetic
absence, shared-boundary roots, and degenerate boxes with/without a pole.

The shared refinement engine preserves the original ordinary subdivision API
and zero/successor equations. Exact constrained split equivalences retain the
same external region in both closed children. No additional FP assumptions,
app/release/dependency/CI changes, merges or denied-source retries. Depth is not
a work/time bound; no convergence or exact-thesis correspondence is claimed.

## Domain/search cross-milestone consolidation (2026-11-07)

Branch `test/domain-search-integration`, based on #58 at
`7ea8ab5ad52f84209159f461cccb057a5f230b5c`. No production Lean module, API,
backend, dependency, or axiom policy changed. The fresh integration fixture passed
its focused kernel check and namespace audit (20 declarations including auxiliaries).

`./check.sh` exited 0: full build, standalone audit (632 named checks and 1,201
namespace declarations), and 14 Python tests in 116.628 seconds. All 68 root
modules and 15 fresh semantic fixtures pass coverage checks. No warnings/errors.
Log: `/workspace/lean-tools/domain-search-integration-check.log`. The audit
rejection controls pass unchanged. 67 local documentation links/headings and
`git diff --check` passed.

The fixture proves agreement of singleton success and affine guards for arbitrary
generated reciprocal sums. An independent exact zero-set proof for `1/x + 1/y`
supports point/pole/range/search controls and a stricter external-domain
counterexample. Domain certainty does not imply a zero; a missing interval range
does not imply undefinedness; presence for one region cannot ignore extra holes.

GitHub metadata for #44–#58 was inspected: all open/unmerged at the heads recorded
in REVIEW_STACK; #46–#58 predecessor bases matched exactly. The NonzeroDomains
core was checked byte-identical against #45. This does not validate a combined
#44/#45 integration tree. Historical snapshots are preserved and labelled.
No merge, rebase, retarget, hosted CI, FP change or denied-source retry occurred.

## Independent-branch integration preparation (2026-11-07)

Branch `docs/lean-merge-plan`, based on #59 at
`050ffd22c9ae0e4374045bbf599514966516c6d1`. Documentation only; no production or
fixture source changes. GitHub metadata rechecked #44–#59 as open/unmerged at
the full heads listed in MERGE_PLAN. Chain predecessor bases match exactly.

Tree-only `git merge-tree --write-tree` analysis returned exit 1 with content
conflicts: #45/#59 in eight files, #44/#59 in five files, #44/#45 in five files.
The files and safe-resolution obligations are recorded in MERGE_PLAN. This
writes unreferenced Git tree objects, not merge commits or refs; the index and
worktree were unchanged by the analysis. Scratch outputs:
`/workspace/lean-tools/merge-review/{45-with-59,44-with-59,44-with-45}.txt`.

Original source bytes were extracted with `git show` into that scratch directory.
#45's NonzeroDomains fixture passed against #59 libraries (19 audited
declarations). #44's GuardedSimplification compiled with Lean 4.19.0 using an
isolated import overlay; its original ThresholdCertificates fixture passed
(70 audited declarations), as did its three public theorem audits. Only the
existing axiom allowlist occurred. Guarded check log:
`/workspace/lean-tools/merge-review/guarded-check.log`. No warnings/errors.

These targeted compatibility checks supplement #59's full validation; they do
not constitute a fully resolved combined-tree build. The plan explicitly requires
that build and registration/link checks after actual conflict resolution.
68 local links/headings and `git diff --check` passed for this documentation
increment. No merge, rebase, retarget, hosted CI, FP change or source-access retry.

## Repository-source concordance update (2026-11-07)

Branch `docs/thesis-paper-source-map`, based on #60 at
`7c1997d5b785bf7b5cf9d3063b9a0cabb4706cc1`. Documentation only. The graphing
repository's existing technique inventory and September 23 source-led review
provide the navigation baseline; this is not a replacement inventory.

Sources are pinned to graphing commit
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Selected original PDF pages were
rendered and visually inspected: thesis PDF pp.7–8, 36, 40, 43–46, 50–53;
paper PDF pp.1, 6–7. The updated concordance records the scope, exact page
references, Markdown transcription differences, and separate paper track.
The paper renderer emitted ICC profile warnings but the pages were readable.
No blanket transcription certification is claimed.

The GitHub text connector could not deliver the binary PDF. An ordinary clone
of the separately authorized graphing repository supplied both PDFs successfully.
No denied website request was retried or bypassed. The existing source-access
history is retained, with the repository-copy availability update stated separately.

The local combined integration rehearsal remains frozen at tree
`d12791efa919085a5540d604c68a44754047807a`; it is not included in this branch.
Its full validation and source-union review are in
`/workspace/lean-tools/merge-review/REHEARSAL_RESULT.md`. This documentation
update neither merges #44/#45 nor claims their ancestry has been integrated.
The #60 introduction now correctly distinguishes #47–#59 predecessor matches
from #46 targeting main.

58 local links/headings in the changed concordance and plan passed, as did
`git diff --check`. No Lean source, FP contract, dependency or CI changes;
no repeat Lean build was needed for this documentation-only update.

## Finite-rational affine source correspondence (2026-11-07)

Branch `proof/affine-coefficient-correspondence`, based on #61 at
`be6fc0b2f4b438aa391597f5585bc77b1a0b6e6d`. Source navigation starts with graphing
inventory F06 and its source-review ledger, pinned to graphing commit
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. The original thesis §2.9.3,
printed pp.28–29/PDF pp.44–45, was visually checked in the preceding source
review; this increment matches its coefficient semantics and non-collapsing
condition only for finite rational coefficients.

Focused LinearIntervals/LinearEvaluator builds and the fresh AffineCorrespondence
fixture passed (21 audited declarations including generated auxiliaries).
`./check.sh` exited 0: full build, standalone audit with 639 named checks and
1,210 namespace declarations, and 14 Python tests in 127.058 seconds. All 68
root modules and 16 fresh semantic fixtures pass integration coverage. No
warnings/errors. Log: `/workspace/lean-tools/affine-correspondence-check.log`.
Seven added public theorems have named audits. The allowlist remains `propext`,
`Classical.choice`, `Quot.sound`; rejection controls pass. 126 local links/headings
in the four updated guides and `git diff --check` passed.

The fixture checks negative slopes, representation existence and failure,
nonlinear/out-of-domain counterexamples, evaluator-driven source cancellation,
its exact zero set, ordinary [-1,1] subtraction and a nonconstant band. Existing
proofs are reused, and no new root module, interval structure or evaluator is
introduced. Conversion functions have both round trips, value equality,
containment translation and necessary/sufficient ordering proofs.

No extended-real coefficient, optimal demotion, source-wide equivalence or IEEE
implementation claim is made. No FP assumptions, dependency/CI/app changes,
merges or denied-source retries. The earlier combined #44/#45 rehearsal remains
separate and has not been rebuilt to include this later milestone.

## Constant-interval source embedding (2026-11-07)

Branch `proof/constant-interval-embedding`, based on #62 at
`3b317c38df9cbeb482df7e18db3670bd23f01898`. Source navigation uses graphing
inventory F06 and its source-review ledger at commit
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Thesis §2.9.4,
printed p.30/PDF p.46, supplies the zero-slope injection and an interval-extension
homomorphism claim. This increment proves the finite-rational injection and
preservation of the existing concrete addition, subtraction and multiplication
operations; it does not formalize the source's general operator construction.

Focused builds and the fresh ConstantEmbedding fixture passed (22 audited
declarations). `./check.sh` exited 0: full build, standalone audit with 646 named
checks and 1,217 namespace declarations, and 14 Python tests in 173.048 seconds.
All 68 root modules and 17 fresh semantic fixtures pass integration coverage.
No warnings/errors. Log: `/workspace/lean-tools/constant-embedding-check.log`.
Seven new public theorems have named audits; the axiom allowlist remains
`propext`, `Classical.choice`, `Quot.sound`, with rejection controls passing.
132 local links/headings in the four updated guides and `git diff --check`
passed.

The fixture checks the nested polynomial (x+y)*(x-y), its exact computed
interval [-42,28], an actual value and enclosure, and distinct constant images.
Controls retain ordinary dependency loss, demonstrate that the hull does not
commute with multiplication on arbitrary linear intervals, and show why the
interpreter correspondence is conditioned on successful linear interpretation:
ordinary guarded division can succeed where the polynomial interpreter returns
unknown. No replacement evaluator or root module is introduced.

No extended-real coefficients, optimal interval-extension correspondence, FP
implementation correctness, new FP assumptions, dependency/CI/app changes or
merges. The earlier combined #44/#45 rehearsal remains separate and has not
been rebuilt to include this later milestone.

## Quadratic fixed-chord corrections (2026-11-07)

Branch `proof/quadratic-chord-corrections`, based on #63 at
`4845d6bd2f2d53ea1fa44ed65b9500c456c54d70`. Consulted graphing inventory F07
and source-review records at `18f2e0e22a4a5a7893a87252bd0722c919d9a546`, then
visually checked thesis §2.9.5 on printed p.30/PDF p.46 and SIGGRAPH §5 on PDF
p.3. The thesis introduces extended-real quadratic coefficients and defers
demotion. The paper passage specifies ordinary interval arithmetic. These
finite-real sharp-correction theorems are a derived representation bridge,
not a claimed transcription of a source theorem or later demotion algorithm.

Focused LinearMultiplication/LinearEvaluator builds and the QuadraticChord
fixture passed (11 audited declarations). The initial concave-example proof
needed algebraic normalization; the enforced audit rejected its unfinished
proof before correction. The final full `./check.sh` exited 0: build, standalone
650 named audits and 1,221 namespace declarations, and all 14 Python tests in
138.732 seconds. Integration covers 68 root modules and 18 fresh fixtures.
No warnings/errors in the final Lean check log:
`/workspace/lean-tools/quadratic-chord-check.log`.
All four new public theorems have named audits. The unchanged allowlist is
`propext`, `Classical.choice`, `Quot.sound`; rejection controls pass.
137 local links/headings across four updated guides and `git diff --check`
passed.

Controls cover positive, negative and zero curvature, insufficient correction,
extrapolation outside the unit interval, and incomparable affine lower bounds.
An interpreter-driven square example has a separate Value witness, semantic
enclosure proof, and equality at the sharp lower bound's midpoint. General
coefficients are real; the affine-product representation uses rational inputs.
The two iff theorems prove optimality only among vertical shifts of the same
endpoint chord. No new root module, evaluator, partial-domain behavior or FP
assumption. No dependency/app/CI changes or merges. The separate combined-tree
rehearsal remains untouched and does not include this milestone.

## Two-parameter affine non-collapse (2026-11-07)

Branch `proof/two-parameter-affine-order`, based on #64 at
`d8b7352aa8bc7e203e1142a4719c3f259ed346de`. Source navigation used graphing
inventory F06/F07 and the existing source-review ledger at
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Original thesis §§2.9.6–2.9.7,
printed pp.30–31/PDF pp.46–47, establish independent parameters and pointwise
non-collapse. The finite four-corner criterion is derived here, rather than
attributed to a separately stated source theorem. Scope is two independent
parameters and finite rational coefficient forms; the supporting real affine
lemma permits arbitrary real coefficients.

Focused AffineDomainGuards build and the TwoParameterBounds fixture passed
(16 audited declarations including generated auxiliaries). Full `./check.sh`
exited 0: build, standalone audit with 654 named checks and 1,226 namespace
declarations, and 14 Python tests in 174.770 seconds. All 68 root modules and
19 fresh semantic fixtures pass coverage. No warnings/errors in the final log:
`/workspace/lean-tools/two-parameter-check.log`.
Four new public theorems have named audits; the axiom allowlist remains
`propext`, `Classical.choice`, `Quot.sound`, with rejection controls passing.
143 local links/headings in four updated guides and `git diff --check` passed.

The positive fixture uses mixed-sign coefficients and connects a computed
acceptance to actual expression Value semantics at arbitrary square points.
Counterexamples cover diagonal-only checking, omission of the fourth corner,
nonlinear functions, extrapolation and interpreting a false result as absence.
The test is equivalent to nonempty fibers of existing FunctionalBounds
throughout the square; no replacement representation/evaluator is added.

No extended-real coefficient validity, arbitrary-dimensional algorithm,
nonlinear criterion, FP behavior or paper branch-choice semantics is claimed.
No FP assumptions, partial-domain behavior, dependencies, app build or hosted
CI changed. No merges or denied-source retries. The earlier combined-tree
rehearsal remains untouched and excludes this later milestone.

## Universal input-domain semantics milestone (2026-11-07)

Branch `proof/universal-input-domains`, based on #65 at
`e2c806c09b043cda292c1b176cfe0db35bacf902`. Source navigation used graphing
inventory F08/F15 and its source-review ledger at
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Visually rechecked thesis
§§2.11.1–2.11.2, printed pp.34–35/PDF pp.50–51, and SIGGRAPH §8/PDF p.4.
The PDF's three-valued equivalence overrides the damaged Markdown implication.
The layer interprets domain compatibility propositionally, preserves every
admitted input witness, and relates logical Boolean extrema to domain precision
on nonempty fibers. It does not formalize the full truth algebra or λ arithmetic.

Focused UniversalDomains build and fixture passed (27 audited declarations).
Initial fixture elaboration issues were corrected; unfinished proofs were
rejected by the enforced audit. Final `./check.sh` exited 0: full build,
standalone audit with 663 named checks and 1,237 namespace declarations, and all
14 Python tests in 143.043 seconds. Integration coverage includes 69 root
modules and 20 fresh semantic fixtures. No warnings/errors in the final log:
`/workspace/lean-tools/universal-domains-check.log`.
All nine public theorems have named audits. The allowlist remains `propext`,
`Classical.choice`, `Quot.sound`; rejection controls pass. 150 local links/headings
in the four updated guides and `git diff --check` passed.

The fixture proves actual partial reciprocal behavior at inputs 0 and 1,
exhibits a valid existential contract that fails universal definedness, and
corrects it with an uncertain exact envelope. It tests same-input addition,
vacuous empty fibers, and incompatible separately chosen input witnesses.
A guarded reciprocal example certifies all admitted x in [1,2], preserves an
external hole, and projects only after proving input nonemptiness. No numerical
value from totalized division is accepted without a Value proof.

One new root module groups compatibility, universal soundness, projection,
logical exact envelope/precision, same-input composition, restriction, and
existing guarded evaluator integration. Existing APIs are preserved. The
admitted-input and relation interpretations remain explicit caller obligations.
The exact envelope is logical, not an executable inference procedure; its
empty-fiber convention is not asserted equivalent to the source's convention.
Symbolic intervals, floating conversion, extended-real values, domain demotions
and the full property calculus remain documented gaps. No FP assumption,
application, dependency-version or hosted-CI changes; no merges. The separate
combined-tree rehearsal remains untouched and excludes this later milestone.

## Partial square-root domain model (2026-11-07)

Branch `proof/square-root-domain-model`, based on #66 at
`35eec824008be8f9bd9510431f74f4c94b1a0bf2`. Source navigation used graphing
inventory F08/F15 and its source-review ledger at
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Original thesis §2.11.5,
printed p.36/PDF p.52, and SIGGRAPH §8/PDF p.4 were checked visually. The paper
supplies the precise three branches; exact Real.sqrt replaces rounded endpoint
operations. The apparent [-1,-1] typo in the thesis's final decorated example
and the different absent payload conventions are recorded, not silently equated.

Focused SquareRootDomains build and fixture passed (16 audited declarations).
The new mathlib sqrt import required building additional components of the
existing pinned dependency. An initial fixture invocation preceded its completed
build; after that, two fixture lemma-name/normalization issues were corrected.
Final `./check.sh` exited 0: full build, standalone audit with 669 named checks
and 1,245 namespace declarations, and all 14 Python tests in 149.265 seconds.
Coverage includes 70 root modules and 21 fresh semantic fixtures. No
warnings/errors in the final log `/workspace/lean-tools/square-root-check.log`.
Six public theorems have named audits; the unchanged axiom allowlist is
`propext`, `Classical.choice`, `Quot.sound`, with rejection controls passing.
156 local links/headings in four updated guides and `git diff --check` passed.

The independent fixture checks negative/mixed/nonnegative ranges and the zero
boundary, rejects totalized negative square root as a partial value, and shows
why loose bounds can remain uncertain for actually defined inputs. It composes
nested roots and same-input addition, preserves an external hole, and connects
to the existing guarded evaluator with its enclosure/definedness hypotheses.

The model is noncomputable exact-real arithmetic. There is no new Expr syntax,
rational sqrt algorithm, directed-rounding assumption or IEEE implementation
claim. Nonnegative branch equivalence states endpoint ordering explicitly;
negative payloads are irrelevant because no result is possible. No dependency
version, app build or hosted-CI change; no merges. The separate combined-tree
rehearsal remains untouched and excludes this milestone.


### Square-root source wording correction (2026-11-07)

Independent review corrected the preceding receipt's interpretation of the
printed [-1,-1] example. Its uncertain domain permits undefinedness, and the
numeric enclosure is vacuous without any value. It is loose but sound, not a
false assertion. A typo remains plausible but unestablished. Current guides and
PR wording now distinguish this from the paper algorithm's precise absent
classification. No Lean source or hypotheses changed; the preceding full check
remains applicable. Local links/headings and diff checks were repeated.

## Property-composition source obstruction (2026-11-07)

Branch `test/property-composition-source-review`, based on corrected #67 at
`59d376a668e142b69051ab6cd46bfbff9b30df94`. Source navigation used inventory
F09 and the source-review ledger at graphing commit
`18f2e0e22a4a5a7893a87252bd0722c919d9a546`. Checked the original thesis
§2.12 on printed pp.36–37/PDF pp.52–53 and SIGGRAPH §10/PDF p.5. The literal
unary specialization of the printed weak-checkability direction is obstructed
by a constant outer function and a discontinuous total real child. The valid
sufficient direction is proved independently; no intended correction is assumed.

The fresh PropertyComposition fixture passed (8 audited declarations including
auxiliaries). An initial composition-lemma invocation was corrected before
validation. Full `./check.sh` exited 0: build, standalone 669 named checks and
1,245 namespace declarations, and 14 Python tests in 154.167 seconds. Coverage
includes 70 root modules and 22 fresh semantic fixtures. No warnings/errors in
the final log `/workspace/lean-tools/property-composition-check.log`.
The existing allowlist and rejection controls pass; fixture namespace auditing
covers every new theorem. 160 local links/headings in four updated guides and
`git diff --check` passed.

The test derives discontinuity from the existing intermediate-value theorem,
then proves existence of a point where the composite check holds and recursive
child check fails. Only ordinary total real functions and a true leaf flag are
used. This is distinct from the earlier square-root wording issue: that loose
interval result remains sound under uncertain definedness. #67's current docs
and PR body were corrected separately; its proofs were unchanged.

No production Lean API, FP assumptions, dependencies, app or CI changes. A
generic property framework remains deferred pending a decision on the intended
specification or additional source hypotheses. Existing specific continuity
proofs remain valid. No merges; the separate combined-tree rehearsal is intact.


<!-- Historical material from PR #44; original milestone claims and validation follow unchanged. -->

## Guarded threshold cancellation — 2026-11-07

Branch feat/guarded-threshold-cancellation, based on #43 at a3500ad. Pinned
Lean 4.19.0 and unchanged mathlib revision. Full `./check.sh` exited 0: build,
standalone enforced audit, 579 named checks, 1,101 namespace theorem/axiom
declarations, all 60 root modules covered, and all 14 enforcement/integration
tests passed (77.995s for the Python suite), including four fresh semantic
fixtures. The expanded ThresholdCertificates fixture also passed a focused
namespace audit of 70 declarations. Final log:
/workspace/lean-tools/guarded-cancel-check.log. No warnings/errors in the full run.

All three public core theorems have named audits under the unchanged
propext/Classical.choice/Quot.sound allowlist. Source scans found no sorry,
admit, custom axiom or native_decide in the new core/changed fixture. Initial
fixture elaboration required correcting a substituted variable name and stating
the zero-division counterexample existentially before dependent elimination;
both were resolved before the full run. `git diff --check` passed.

The targeted rewrite is bidirectional in actual ConditionalValue semantics for
all coordinates/results. The fixture retains its independent original-expression
value-one proof, computes a successful rewritten cover, and transports the full
SoundOn contract back to the original partial coordinate relation. Endpoint
existence, zero exclusion and the coordinate hole are checked. Negative controls
preserve undefined guards, an active false-branch pole at equality and unknown
checking, and reject unguarded self-division by zero. Prior genuinely unbounded
pole/no-finite-cover tests continue to pass.

Rule selection is explicit; there is no automatic matcher, general simplifier,
evaluator replacement, FP assumption change, application change or merge.


<!-- Historical material from PR #45; original milestone claims and validation follow unchanged. -->

## Numerical nonzero-domain certificates (2026-11-07)

Based on merged main `8ce2199f6d2d72c0c47269d02b8e1f1aa8cde7f0`, independently
of pending #44. `./check.sh` passed: full Lean build, standalone enforced audit,
579 named audit commands, 1,102 imported namespace theorem/axiom declarations,
60 root modules, and all 14 Python enforcement/integration tests. The registry
now runs five fresh core-only semantic fixtures. The new NonzeroDomains fixture
also passed focused elaboration and namespace auditing (19 declarations), with
no warnings. Full log: `/workspace/lean-tools/nonzero-domains-check.log`.

Controls cover the exact punctured reciprocal domain, exclusion at the pole,
unknown whole-hull reciprocal evaluation, independent partial-expression
semantics, indistinguishable zero-only/one-only relations under loose bounds,
and preservation of absent input domains. Three new public core theorems have
named audits. Allowlist unchanged: `propext`, `Classical.choice`, `Quot.sound`.
No proof placeholders, new axioms, or native proof shortcuts were added.
`git diff --check` passed. No application, FP assumptions or hosted CI changes.

## Public-operation coverage and finite basic operations (2026-11-07)

Baseline: merged main `3975a5e1696e59c337093435ffce0748f074a057`.
This proof branch inventories all 58 public functions across four headers;
`OPERATION_COVERAGE.md` records header blob IDs and distinguishes merged proofs,
new branch proofs, evaluator integration, domain limitations and future C/IEEE
refinement. Historical integration receipts above are not rewritten.

`BasicIntervalOps` adds six finite rational operations and eight named theorems.
`lake build BasicIntervalOps` exited 0. The fresh independent fixture exited 0
and its namespace audit passed 21 theorem/axiom declarations, covering source
examples, sign/zero cases, whole-box composition, hull-vs-union and shared-boundary
intersection. Both header-ledger Python controls passed. Local file-link targets
in the four changed/new guide files passed (177 checked). `git diff --check` passed.

Environment recovery: the resumed workspace lacked the pinned mathlib checkout.
The exact pinned source `c44e0c8ee63ca166450922a373c7409c5d26b00b` was restored from
its public Git repository. The normal cache downloader could not write its default
home-cache path; a workspace-local XDG cache fixed that filesystem issue. Cache
requests to `https://lakecache.blob.core.windows.net/mathlib4` then returned HTTP
403 (0 of 6,641 downloaded). Those requests were not retried or redirected around
the restriction. Compilation proceeded locally from the pinned source instead;
no dependency pins or floating-point assumptions changed.

Full `./check.sh` then exited 0: Lake build, standalone audit (680 named checks,
1,272 namespace theorem/axiom declarations), and all 16 Python tests in 155.726s.
There are 72 registered library roots and 24 fresh semantic fixtures. No warnings
or errors were reported. The existing negative audit controls still reject sorry
and custom axioms; the allowlist remains propext/Classical.choice/Quot.sound.

During the run, documentation was extended following John's request to reference
both thesis and code as work proceeds: each coverage row now links its C
implementation and identifies a source lead or missing source proof. The ledger
parser was adjusted for those links and both inventory controls were rerun
successfully. Final guide checks passed 179 local file-link targets and verified
all referenced thesis/paper Markdown anchors against the pinned repository copies.
Only explicitly identified PDF checks assert precise source correspondence.
Final `git diff --check` passed. The prebuilt cache remains unavailable (403), but
local source compilation resolved the build blocker without bypassing restrictions.

## 2026-11-08: monotone endpoint bounds and floor/ceiling

Based on PR #69 head `bb363632581a79259dba29790c2e57701cce48a3`, branch
`proof/monotone-integer-bounds`. New core and fresh semantic fixture compiled
individually. Full `./check.sh` exited 0: Lake build, standalone audit with
686 named checks and 1,282 namespace declarations, and all 16 Python tests in
165.170s. There are 73 registered library roots and 25 semantic fixtures; the
new fixture audits 17 declarations. The unchanged allowlist is propext,
Classical.choice and Quot.sound. Negative audit controls passed.

The fixture checks the source floor example, negative inputs, integer endpoints,
least-enclosure versus discrete-image distinction, discontinuity, antitone bounds
and whole-box exclusion. No evaluator syntax, C implementation or FP assumptions
changed. Full output is retained locally at
`/workspace/lean-tools/integer-bounds-check.log`.

The subsequent documentation-only source assessment visually checked thesis PDF
pp. 35–36 and 48–49 for the Tupper-first FP gap map. No new mathematical claim
or FP assumption was introduced by that assessment.

## 2026-11-08: first compiled hardware interval addition

Branch `proof/hardware-directed-addition` preserves the preceding monotone-bound
commit and adds an explicitly conditional hardware result theorem. The unchanged
Lean 4.19.0 toolchain built the complete library and passed the standalone axiom
audit: 688 named checks and 1,288 namespace declarations. There are 75 registered
library roots and 26 fresh semantic fixtures. The new fixture independently
passed its four-declaration audit. No new axiom was added.

The initial `./check.sh` ran all 16 Python tests in 120.556s: 15 passed, and the
module-inventory test correctly rejected the new nested executable client. The
policy was updated to inventory exactly `hardware/Main.lean`, while still rejecting
other unregistered nested sources. The complete affected test then passed in
58.368s (`python3 -m unittest discover -s tests -p test_project_integration.py
-k all_modules -v`). Proof files were unchanged after their successful audits.
This is validation across the initial run and focused correction, not a claim
that the original full command exited zero.

`./hardware/check.sh` exited 0 on x86_64 using GCC 14.2.0 for the adapter and
the pinned Lean compiler for the executable. The adapter object contained hardware
`addsd`. Compiled Lean assertions passed for positive/negative halfway sums,
interval corners, subnormals, signed cancellation, overflow/infinity/NaN unknowns,
and environment restoration (four rounding modes and exception flags). The final
run additionally checked unknown under FTZ/DAZ. These are empirical observations,
not proofs of the adapter contract or C/FFI refinement.

Logs: `/workspace/lean-tools/hardware-add-full-check.log` and
`/workspace/lean-tools/hardware-add-execution.log`. Documentation checks passed
205 local file targets; final diff whitespace checks passed. Remote main was
rechecked at `4e8a8f4` (PR #69 merged); its Lean tree exactly matches the validated
base `bb36363`. No application build, hosted CI, toolchain pin or FP error/ULP
assumption changed. The native IO extern is outside proof checking; its throwing
logical fallback is not claimed equivalent to the native implementation.

## 2026-11-08: PR #70 final-head qualification

The independent review requested a clean full run instead of relying on the
preceding split result. `./check.sh` was rerun against reviewed code head
`81c857a06f4d0a56f073dd3452fdbf1ab9ad7f83`. This qualification changes documentation
only; no Lean proof, runtime source, build script or test policy changed.

The complete `./check.sh` exited **0**: Lake build, standalone axiom audit
(688 named checks; 1,288 namespace declarations), and all 16 Python tests
in 173.114s, including all 26 fresh semantic fixtures and audit-negative controls.
This clean result supersedes the earlier split-run qualification.

Actual toolchain output from the same environment:

```text
cc (Debian 14.2.0-19) 14.2.0
clang version 15.0.1 (https://github.com/llvm/llvm-project b73d2c8c720a8c8e6e73b11be4e27afa6cb75bdf)
Target: x86_64-unknown-linux-gnu
Thread model: posix
InstalledDir: /workspace/lean-tools/lean-4.19.0-linux/bin
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
```

Here `cc` compiles the adapter with `-O2 -frounding-math -fno-fast-math
-ffp-contract=off`; `leanc --version` produces the Clang output above, and leanc
compiles/links the generated Lean executable. `./hardware/check.sh` was also
rerun and exited 0, detecting `addsd` and passing all nine reported native checks,
including the environment/FTZ/DAZ controls. No compiler-version inference is needed.

Full logs are retained locally as `hardware-add-final-check.log`,
`hardware-add-final-native.log`, and `hardware-add-final-toolchains.log` under
`/workspace/lean-tools`. The concordance now records the original-PDF mismatch in
§3.1.4's asymmetric-error labels (printed pp. 46–47), with elementary counterexamples;
no current proof uses those printed formulas.

## 2026-11-08: hardware-directed subtraction

Based on merged PR #70, main `ee964e6272bf04b665165d1dc37bddb569f7a48c`, branch
`proof/hardware-directed-subtraction`. The operation reuses the existing endpoint
representation and assembly, and shares native rounding/environment handling with
addition. The new proof is conditional on observed subtraction-call contracts;
no decoder, FFI or physical-hardware verification is claimed.

A clean full `./check.sh` exited **0**: Lake build, standalone audit (689 named
checks; 1,289 namespace declarations), and all 16 Python tests in 170.631s.
There are 76 library roots and 27 fresh semantic fixtures. The new four-theorem
fixture independently passed before the full run. The allowlist is unchanged.

The final `./hardware/check.sh` exited **0**, requiring both `addsd` and `subsd`
in the adapter object and passing all 18 reported native checks. Nine subtraction
checks exercise crossed endpoints, positive/negative midpoint rounding, the
midpoint just below one, subnormal difference, signed cancellation and unknown
on overflow/infinity/NaN. Existing addition checks remain. Both operations are
checked for environment restoration across four rounding modes, exception-flag
preservation and FTZ/DAZ rejection. These are empirical controls, not a proof of
the adapter contract.

Actual compilers: `cc (Debian 14.2.0-19) 14.2.0`; `leanc --version` reports Clang
15.0.1 (`b73d2c8c720a8c8e6e73b11be4e27afa6cb75bdf`), targeting
`x86_64-unknown-linux-gnu`; Lean remains 4.19.0 (`6caaee842e94`). No pin changed.
Logs are `/workspace/lean-tools/hardware-sub-full-check.log`,
`hardware-sub-native.log` and `hardware-sub-toolchains.log` in the same directory.

Tupper §3.2.22 (printed p. 64 / repository PDF p. 80) was visually checked against
the source inventory. The operation guide links that source and the pinned C
implementation, and prioritizes remaining API work. Documentation checks passed
200 local file targets; `git diff --check` passed. Only a runtime comment and
documentation changed after the full check started; the final native check was
rerun after that comment edit. No mathematical assumptions, application code,
release dependency or hosted CI changed.

## 2026-11-08: multiplication foundation, selection decision pending

Branch `proof/hardware-multiplication-foundation` starts at PR #71 head
`f636155806a16ba8b0b02f8b32790ad2b36cded3`. It reuses the real four-product lemma,
proves rounded-corner and selected-outer-bound consequences, and demonstrates
native directed corner products. It does not install a native selector or claim
a completed hardware interval multiplication operation. The proposed finite
comparison/selection contract remains unadopted, pending parent/user review.

Clean full `./check.sh` exited **0**: library build, standalone allowlist audit
(692 named checks; 1,292 namespace declarations), and all 16 tests in 171.997s,
including 28 fresh semantic fixtures. There are 77 library roots. The source-example
fixture was extended before the full run reached the fresh-fixture phase; that
final fixture was checked by the successful full run. The same final native client
was separately rebuilt and executed successfully: all 25 reported checks passed,
including observed hardware `mulsd`, nonexact products, both signs of underflow,
overflow and zero/infinity unknowns, and the thesis example's four corner products.

No selector correctness was assumed in these checks or proofs. The new selected-
bounds theorem takes real inequalities as explicit proof obligations and does not
assert them about native Float comparison. See `HARDWARE_MULTIPLICATION.md` for the
precise proposed additional contract and the representation-model alternative.

Compiler versions remain GCC 14.2.0 for the C adapter, leanc's Clang 15.0.1, and
Lean 4.19.0. Actual output and complete logs are retained in
`/workspace/lean-tools/hardware-mul-foundation-{toolchains,check,native}.log`.
The repository PDF's printed pp. 67–68 were visually checked. File links in the
new guide and final diff whitespace checks passed. No new axiom, application build,
toolchain pin, hosted CI, or extra FP assumption was introduced.

## 2026-11-08: completed multiplication with approved finite selection

John approved finite native min/max ordering in the adapter contract after reviewing
its relationship to IEEE 754 and Tupper §3.1.1. The previous foundation record above
remains a historical snapshot. This completion adds the shared executable
`assembleFour` and its enclosure theorem under four multiplication-call contracts
and two finite selector contracts. No new axiom or toolchain change was introduced.
The branch remains stacked on PR #71 head `f636155806a16ba8b0b02f8b32790ad2b36cded3`.

Clean full `./check.sh` exited **0**: library build, standalone audit (693 named
checks; 1,294 namespace declarations), and all 16 Python tests in 212.246s.
There are 77 library roots and 28 fresh semantic fixtures. The multiplication
fixture independently passed its seven-declaration audit, including application of
the assembled theorem, rejection of a bad minimum selector and all four missing-
corner positions. No mathematical source changed after this full check started.

The compiled native check exited **0**, passing all 29 reported checks. The former
point-only multiplication helper was replaced by the complete interval operation.
Tests include mixed-sign and negative intervals, the source `[-2,3] × [5,7]` example,
nonexact products, both signs of underflow, and unknown when just one corner
overflows. The raw-corner checks, addition/subtraction regressions and environment
controls remain. The adapter object contains `mulsd`; finite min/max selection runs
in compiled Lean. Native tests do not prove the decoder, FFI, compiler or hardware.

Actual compiler versions were recorded again: GCC 14.2.0 (Debian 14.2.0-19) for
the adapter, leanc's Clang 15.0.1 (`b73d2c8c720a8c8e6e73b11be4e27afa6cb75bdf`),
and Lean 4.19.0 (`6caaee842e94`), on x86_64. Logs are
`/workspace/lean-tools/hardware-mul-{full-check,native,toolchains}.log`.

The original PDF's printed p.45 / PDF p.61 was visually checked: §3.1 assumes IEEE
754 and §3.1.1 lists min/max as exact functions. The current guide documents the
approved finite-only interpretation, excluded NaNs, signed-zero tie freedom, and
remaining implementation trust boundary. Checks passed 197 local documentation
targets and final diff whitespace checks. No application code or hosted CI changed.

## 2026-11-08: multiplication exception-restoration control

Independent review requested an actually inexact multiplication in the environment
probe. Each of the four ambient modes now first evaluates volatile
`2^-1074 × 0.5` and requires both FE_UNDERFLOW and FE_INEXACT to be raised. After
clearing those flags and establishing FE_INVALID as the caller state, the directed
wrapper repeats that underflowing multiplication and must restore exactly the
caller flags and rounding mode. The probe holds exceptions while testing and
restores the original environment on exit.

`./hardware/check.sh` exited 0 with all 29 checks passing, including this strengthened
control. Log: `/workspace/lean-tools/mul-restoration-strengthened.log`. Only the
native test probe changed; mathematical definitions and proofs are unchanged from
the clean full run above. Final `git diff --check` passed.

## 2026-11-08: finite guarded hardware division

Built on PR #72 head `a8190fbff7f7d131f8068a1f8c29c960a8434f77`, preserving its
strengthened underflow restoration probe. `HardwareDivision` proves strict zero
exclusion, real four-quotient bounds and conditional assembled enclosure together
with denominator nonzero. The generic decoded hull helper is shared with the
existing multiplication theorem; its public statement is unchanged. Finite
comparison agreement and zero decoding are explicit representation obligations;
there are no new axioms, error budgets or toolchain changes.

`./hardware/check.sh` passed all 40 native checks. The adapter object contains
`divsd` as well as the earlier add/sub/mul instructions. New cases include either
sign of denominator, rounded 1/3, signed underflow, zero-touch/cross rejection,
partial overflow and exceptional inputs. The environment test directly establishes
that 1/3 raises INEXACT before checking restoration of caller flags and modes.
The independent semantic fixture passed its eight-declaration audit, including a
complete assembled theorem client and a deliberately incorrect comparator control.

Actual compiler versions: adapter GCC 14.2.0 (Debian 14.2.0-19); leanc Clang 15.0.1
(`b73d2c8c720a8c8e6e73b11be4e27afa6cb75bdf`), x86_64; pinned Lean 4.19.0.
Logs: `/workspace/lean-tools/hardware-div-{native,fixture,full-check}.log`.
The five updated scope guides passed checks of 214 local documentation targets.
The C public division implementation remains unverified and uses a different
reciprocal-then-multiply algorithm. No application code or hosted CI changed.

The final full `./check.sh` passed: library build, standalone enforced audit
(698 named checks, 1,301 namespace theorem/axiom declarations), and all 16 Python
tests in 179.180s. Coverage includes 78 library roots and 29 fresh semantic fixtures.
All mathematical/runtime source changes preceded this full run; subsequent edits
were documentation only. Final `git diff --check` passed.

## 2026-11-09: directed hardware square root

Fetched and verified main at `7fd4b39dc127dec3be1b96a46cf392d4bcd73d2b`, containing
merged PRs #70–#73, then branched `proof/hardware-square-root`. Repository and
ancestor instruction searches found no AGENTS.md or repository `.agents/skills`.
The resumed cloud runtime was ready; validation stayed on this executor and was
run sequentially rather than concurrently with a native build or on the Mac.

`HardwareSquareRoot` proves conditional endpoint enclosure after clipping the
lower input to zero, bridges the actual assembly to `SqrtValues` with unchanged
witness/domain restrictions, preserves incoming definedness on nonnegative bounds,
and proves absence from a certified negative upper bound. Runtime `none` still
means unknown. The existing approved directed IEEE primitive, finite max and zero
interpretation boundary is explicit; no new global axiom or FP error assumption.
The runtime returns bounds, not decorated domain flags or a new Expr evaluator.

Focused library compilation passed. An initial independent fixture attempt left
sqrt(4) normalization goals unresolved; the enforced audit rejected the resulting
sorryAx. The fixture was corrected with a proved sqrt(4)=2 lemma, then passed its
19-declaration namespace audit. Final fixtures include nonnegative/mixed assembled
enclosure, the SqrtValues bridge, retained external holes, negative-domain absence,
a totalized-root counterexample, wrong-primitive rejection and missing-result
unknown. Exact binary64 squaring checks independently qualify the sqrt(2), largest
finite and smallest-subnormal expected native bit patterns, without a sqrt library.
These rational checks are test oracles, not the executable interval backend.

`./hardware/check.sh` exited 0 with 54 reported native checks (40 regressions plus
14 square-root controls). The adapter object contains sqrtsd and no unresolved
library sqrt symbol. Tests include either domain branch and zero boundary, signed
zero, subnormal input, largest finite value, NaNs, infinities, reversed endpoints
and negative primitive rejection. Each ambient-mode restoration test first checks
that sqrt(2) raises INEXACT, then checks restoration of the caller's flags and mode.
All preceding hardware arithmetic regressions remain enabled.

Compilers: GCC 14.2.0 (Debian 14.2.0-19) for the adapter; leanc Clang 15.0.1
(`b73d2c8c720a8c8e6e73b11be4e27afa6cb75bdf`), x86_64. Lean 4.19.0 and mathlib pins
are unchanged. Native flags add `-fno-math-errno` so the guarded sqrt path uses the
hardware instruction without libm errno handling; this does not verify compilation.
Logs: `/workspace/lean-tools/sqrt-{build,fixture,native,full-check}.log`.

Review compared the proof and client call arguments (clipped lower, original
upper), optional-result behavior and signed-zero scope; independently checked
expected-bit enclosures by exact squaring; and visually checked thesis §3.1,
printed p.45/PDF p.61, and SIGGRAPH §8, PDF p.4, against the repository source copies.
C references are pinned to the verified base. C's negative-input empty result and
other architectures remain outside the proof. No separate reviewer is claimed.
The five updated scope documents passed checks of 220 local link targets. No
application code, hosted CI or toolchain changes were made.

Final full `./check.sh` exited 0: library build, standalone audit (702 named
checks, 1,305 namespace declarations), and all 18 Python tests in 241.928s.
Integration coverage includes 79 library roots and 30 fresh semantic fixtures.
All proof/runtime/test sources preceded this full run; only documentation changed
after it began. Final diff whitespace check passed. No push or merge of unrelated
work is part of this milestone.

## 2026-11-09: square root on the published standalone GIA baseline

The actual public gia main was fetched and verified at
`1f67388d6e11a3eb3677900fd9826899433935e1`, with sole parent
`5205f7794e34d6841b7bd3bd6e9898caaf743ab1`. Compared with the local migration
baseline, differences were exactly LICENSE, COPYRIGHT, README.md, THIRD_PARTY.md
and MIGRATION.md, and their diffs matched the owner-applied license/documentation
changes. The MIT LICENSE blob remains identical to the initial gia commit.

The separate square-root review preserves all 110 Lean source files byte-for-byte
from relgraph #74 head `f7cfea863529e48dffddc393cb9fb25d41ea9b03`. LICENSE,
COPYRIGHT and SCOPE.md remain byte-identical to published gia main. No mathematical
scope or floating-point assumption changes were introduced. Current migration
framing was corrected without rewriting historical validation receipts. Original
relgraph #74 is not merged or closed by this transfer.

All 330 local documentation targets passed; explicit optional API comparison
passed five tests, including changed/missing-header controls. Full qualification
uses only the existing cloud Lean/mathlib caches, sequentially with native checks;
no Mac workload or hosted CI is added. Logs are in `/workspace/gia-followup`.

Final full `./check.sh` exited 0: 702 named audits, 1,305 namespace declarations,
79 roots, 30 fresh semantic fixtures, and 21 tests in 321.856s (only the optional
checkout comparison skipped; it passed separately when explicitly enabled).
`./hardware/check.sh` exited 0 with all 54 native checks. GCC 14.2.0
(Debian 14.2.0-19), leanc Clang 15.0.1, and Lean 4.19.0 remain unchanged.
All proof/runtime/test changes preceded this run; later edits were documentation
only. Final diff whitespace checks passed.

## 2026-11-09: hardware sine on [0, 1]

Base: GIA main `a6cb4c8b5d1dd00dc836b3f98eb91409d60efd9e`.
The milestone is described in [HARDWARE_SINE.md](HARDWARE_SINE.md).

- Full `RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal ./check.sh`
  exited 0. The pinned Lean build and fresh audit passed. All 21 Python tests
  passed in 348.820s, with no skips; the explicitly supplied C checkout matched
  the pinned header inventory. All 82 library roots and 31 fresh semantic
  fixtures were covered.
- Enforced axiom audits passed 712 named checks and 1,320 theorem/axiom
  declarations in the project namespace. Only `propext`, `Classical.choice`
  and `Quot.sound` are permitted. New sine fixtures passed their own audit
  of 28 declarations. No `sorry` or new axiom is used.
- `./hardware/check.sh` exited 0: the 54 prior native checks passed, together
  with six unsupported-input controls, one injected division-failure control,
  and 39 supported sine vectors. The independent exact-arithmetic oracle
  checked the observed binary64 results against directed arithmetic and
  analytic enclosures; it did not call libm sine. The adapter disassembly
  retained the checked hardware arithmetic/square-root instructions.
- Observed native point widths, including rounding: 0 at x=0;
  1.5500992064931829e-6 at x=1/2; 0.00019841269841303077 at x=1.
  The proved analytic width is x^7/5040, at most 1/5040; this is not a bound
  on the final interval width, which also includes rounding and dependency.
- A separate source/specification review compared the PDF's printed pp.48–49,
  the partial-domain relation, the range guard, all primitive-to-interval
  contracts, and the shared pure/IO program. An exact-real Lean client checks
  both point 1 and the whole [0, 1] interval. This does not replace independent
  PR review or prove native IO/FFI/compiler refinement.
- Lean 4.19.0; mathlib remains pinned at
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  Native compiler: GCC `cc (Debian 14.2.0-19) 14.2.0`;
  `leanc` uses Clang 15.0.1, on x86_64.
- The public mathlib cache endpoint returned HTTP 403 under the environment's
  network policy. It was not retried or bypassed; the missing dependencies
  were successfully built from the pinned local source instead.

The adapter C file, toolchain pin, dependency manifest and license files are
unchanged. Mathematical bounds and enclosure composition are kernel-checked;
finite decoding, directed primitives, comparison and native refinement remain
explicit adapter obligations. No correctly rounded sine, argument reduction,
full IEEE verification or correspondence to relgraph's MPFR sine is claimed.

## Signed sine endpoints — 2026-11-10

Based on gia main `bb937fa47b22ebb10a77a97fdbb1b10843cf6a35`, which already
contains merged PR #2. This milestone adds `SineEndpoints.lean`, the shared
`signedPoint` / `endpoints` programs, the native client and independent controls.

- Full `RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal ./check.sh`
  exited 0. All 21 tests passed in 193.893s, with no skips, including the explicit
  C API-header comparison, 83 registered library roots, and 32 independently
  compiled semantic fixtures. The rejected-axiom controls remain enabled.
- Enforced audits passed 720 named checks and all 1,328 project-namespace
  theorem/axiom declarations. Only `propext`, `Classical.choice` and `Quot.sound`
  are allowed. No `sorry`, custom axiom or native proof evaluation is introduced.
- Final `./hardware/check.sh` exited 0. All baseline checks passed, plus six new
  unsupported-input controls and three injected failures (reflection, positive
  evaluator, upper endpoint). The oracle checked 39 original natural-interval
  vectors and 73 signed endpoint vectors. Each signed vector matched independent
  exact directed-operation simulation and enclosed nine analytic samples from
  a distinct higher-order alternating-series bound, without calling libm sine.
- Observed [0, 1] native widths: natural interval 1.175198412698413;
  monotone endpoints 0.8416666666666668. Nonnegative signed-vector cases were
  also checked for inclusion in the old native bounds. This is finite test
  evidence, not a universal native precision theorem. The pointwise analytic
  Taylor width remains |x|^7/5040; no correctly rounded sine is claimed.
- A separate specification/diff review checked the pure/IO shared control flow,
  comparison guard, directed reflection, endpoint ordering, partial-domain
  semantics, and source correspondence. Lean controls include signed composition
  through an independent exact-real oracle, an external hole, failure cases and
  the counterexample to global monotonicity. This local review and independent
  oracle testing do not replace independent human PR review or FFI verification.
- Tupper's original PDF printed pp.56–57 was visually checked for §3.2.10's
  monotone endpoint argument and §3.2.12's lower-bound construction. The existing
  §3.1.6 Taylor correspondence remains unchanged. The present claim is restricted
  to real sine on [-1, 1], not the full generalized-domain source treatment.
- Local links in the four edited entry/topic/concordance documents were checked;
  `git diff --check` passed. The FFI adapter, toolchain pin, dependency manifest,
  license and copyright files are byte-for-byte unchanged.
- Lean 4.19.0; mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`;
  GCC `cc (Debian 14.2.0-19) 14.2.0`; leanc Clang 15.0.1; x86_64.
  Missing trigonometric dependencies were built from the pinned local source.
  The previously denied cache endpoint was not retried or bypassed.

No floating-point trust-boundary change: negative reflection uses existing
directed subtraction. Exact decoding of -1 is another instance of the existing
small-constant decoding obligation. Finite decoding, ordering, primitive rounding,
and IO/FFI/compiler/hardware refinement remain explicit assumptions. Unsupported
ranges and failures remain unknown; no argument reduction, general transcendental
library, C-implementation verification or hosted CI is added.

## Certified pi and finite period reduction — 2026-11-10

Base: merged gia main `9ea7d9d13035805a4b3a9f382b4310b808b8f4e9` (PR #3).
The merge was head-guarded at `a36efb893f807c002784a4764f2fced8b8341cca`;
its resulting tree matched the qualified PR head exactly.

- Full `RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal ./check.sh`
  exited 0. All 21 tests passed in 212.221s with no skips, including explicit
  C header/inventory comparison, all 86 registered library roots and 33 fresh
  semantic fixtures.
- Enforced audits passed 728 named checks and 1,347 project-namespace
  theorem/axiom declarations (including generated program helper theorems).
  The new fixture separately passed its 16-declaration namespace audit. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed; no custom axiom,
  `sorry` or native proof evaluation was introduced.
- Final `./hardware/check.sh` exited 0. It retained the 39 original sine and
  73 signed-endpoint vectors and all previous primitive checks, and added
  92 period-reduction vectors, seven rejection controls and an injected
  multiplication failure. The adapter instruction and environment-restoration
  checks passed.
- The independent oracle checked the actual pi bit patterns against rational
  Machin-formula bounds and the exact width 2^-51. Every reduced native result
  matched an exact directed-operation simulation. Nine samples per interval
  were independently checked using a sine series at the ORIGINAL input, not
  the reduced argument; this check does not depend on pi or the runtime
  reduction formula. Test-only rational arithmetic is not used by the runtime.
- Lean proved strict dyadic pi containment from pinned mathlib bounds,
  successful integer-period reduction, finite-search soundness, the concrete
  candidate list and the existing signed kernel's contract. Controls cover
  an independent exact-real composed client, retry/exhaustion/failure,
  external holes and the invalid exact-singleton pi approximation.
- A separate local specification/diff review checked propagation of pi
  uncertainty, the common input witness, integer candidate certificates,
  native/pure shared control flow, exceptional handling and documented scope.
  Tupper §3.1.5, printed pp.47–48, was visually checked in the authorized
  repository PDF. The Markdown quarter/half-offset transcription defect is
  documented; this implementation uses whole-period search, not that formula.
  This local review and oracle testing do not replace independent human PR
  review or verification of the compiled implementation.
- Local Markdown links and `git diff --check` passed. FFI adapter C, toolchain,
  dependency lockfile, license and copyright files are byte-for-byte unchanged.
  No hosted CI was added. Missing pi-bound dependencies were built from pinned
  local mathlib source; the previously denied cache endpoint was not retried.
- Lean 4.19.0; mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`;
  GCC `cc (Debian 14.2.0-19) 14.2.0`; leanc Clang 15.0.1; x86_64.

The runtime tries only periods 0, +1, -1, +2, -2 and requires each successful
residual interval to fit [-1, 1]. For example, [6, 6.5] and [12.25, 12.75] pass;
1.5, [0, 7] and 100 remain unknown. Coverage is not continuous across the full
span, and no all-finite-argument reduction or correctly rounded sine is claimed.
There is no new FP contract: exact decoding is instantiated for the two specified
pi dyadics and small integer coefficients; ordering, directed primitives and
IO/FFI/compiler/hardware refinement retain their existing trusted status.

## Certified cosine and quadrant cover (2026-11-11)

Qualified against merged main `eef2d07b34edfcd6dad9e41a302092c2179c01bd`.

- Full `./check.sh`, with the optional pinned relgraph checkout comparison,
  passed: 21 tests in 223.868 seconds, no skips. Both audit passes accepted
  751 named checks and 1,440 project namespace declarations, using only
  `propext`, `Classical.choice` and `Quot.sound`. Inventory checks cover 92
  library roots and 34 semantic fixtures; the new fixture audits 19 declarations.
- Final `./hardware/check.sh` passed all prior 204 sine vectors, 68 cosine
  vectors and 149 quadrant vectors. The new independent exact directed-operation
  oracle matched native results; 17 original-input analytic samples per new
  vector passed. Whole [-4,4] returned exactly [-1,1]. Controls cover extrema,
  shared boundaries, adjacent floats, subnormals, unsupported inputs, late
  failure after earlier success, and environment restoration.
- The observed cosine point width at x = 1 was 2.4801587301892525e-05,
  including rounding, compared with the proved analytic budget 1/40320.
  Interval dependency and directed rounding may increase widths.
- A local specification review checked common witnesses, all-cell coverage,
  disjointness versus failure, negative phases, endpoint extrema and partiality.
  Independent Lean controls include the cosine endpoint-only counterexample,
  a composed exact-real client, and failure/external-hole controls. This is
  local review plus independent test oracles, not a second-agent or human review.
- Tupper §3.1.6 (printed p.48/PDF p.64) and §3.2.6 (printed p.54/PDF p.70)
  were visually checked in the authorized repository PDF. This construction
  follows the Taylor and cover methods; it is not a verbatim thesis formula
  or a claim of proper/minimal monotonicity partitioning.
- Local documentation links and `git diff --check` passed. Adapter C,
  toolchain, dependency lockfile, LICENSE and COPYRIGHT are unchanged.
  No hosted CI was added, and no denied source/cache access was retried.
- Lean 4.19.0; mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`;
  GCC `cc (Debian 14.2.0-19) 14.2.0`; leanc Clang 15.0.1; x86_64.

There are no new floating-point contract assumptions. Exact literal decoding,
finite comparisons/min/max, directed primitives and IO/FFI/compiler/hardware
refinement remain the existing trusted boundary. Lean proves geometric coverage
and enclosure on success, not unconditional success of every implementation
satisfying enclosure-only contracts. Unsupported inputs or primitive failures
remain unknown. No correctly rounded transcendental or full-range sine claim
is made. See [construction and limitations](HARDWARE_COSINE_QUADRANTS.md).

## Composed sine reduction and global fallback (2026-11-11)

Base: merged GIA #5, `d1caaafb7511d3fc3487e77c9600cc557d1224ee`.
The merge was verified against qualified head `56ee86126799e6bb0b42d32346baf9cdffa8995a`;
there were no tree changes or hosted checks.

- The full project build and both axiom-audit passes accepted 755 named checks
  and 1,445 namespace declarations with the existing standard axiom allowlist.
  No new axioms, `sorry`, or native proof evaluation were added.
- Final `./hardware/check.sh` passed all previous vectors and 267 new global
  sine vectors: 261 refined through period/quadrant composition, 6 used the
  proved global bound. The independent oracle matched directed operations and
  checked nine original-input series samples per interval inside [-16,16].
  Maximum-finite and huge intervals were checked against the exact fallback,
  not a huge-angle numerical oracle. NaNs, infinities, reversed inputs,
  injected refinement failure and environment restoration passed.
- The independent oracle needed explicit nonfinite-rounding rejection for the
  maximum-finite tests; its initial attempt raised Python OverflowError. That
  test harness limitation was corrected, then the complete native suite passed.
- Lean controls preserve refined results, reject unsupported input and prove
  the fallback sound for every real input. The updated independent reduction
  fixture audits 20 declarations. Source/diff review checked both reduction
  levels, common input witnesses, guards and fallback semantics.
- Tupper §3.1.5, printed p.47/PDF p.63, was visually rechecked in the repository
  PDF. The implementation composes certified integer shifts; it does not claim
  to implement the source's fractional-part formula. The damaged Markdown
  quarter-versus-half transcription was not used as authority.
- Adapter C, toolchain, dependency pins, LICENSE and COPYRIGHT are unchanged.
  No hosted CI or new FP assumptions were added. Lean 4.19.0 and pinned mathlib
  remain unchanged, as do GCC 14.2.0 and leanc Clang 15.0.1 on x86_64.

This is conservative all-finite-input handling, not precise full-range argument
reduction or correctly rounded sine. The global fallback has width 2. Pure
wrapper success is proved after an accepted guard; native IO termination and
refinement remain outside the proof. External domains are not enlarged.
See [scope and limitations](HARDWARE_SINE_GLOBAL.md).

Final complete `./check.sh` result: **21 tests passed in 352.166 seconds**, no
skips, including the explicit relgraph checkout comparison, 92 registered library
roots, all 34 fresh semantic fixtures and negative audit controls. Final local
Markdown checks covered 229 links; `git diff --check` passed.

## Bounded automatic dyadic sine reduction (2026-11-11)

Base: merged GIA #6, `0192ef203e059e2b8886bd22615d8ffa6adb922c`.
Its merge tree was verified identical to qualified head
`d6cef1618823922d938b168a794bd7b29ff7fa33`; no hosted checks were configured.

- The full build accepted 759 named audits and 1,455 namespace declarations
  with only the existing standard axiom allowlist. Four new soundness theorems
  cover generation, reversal/concatenation, the sweep, and their shared program.
- The final native suite passed every earlier vector and 138 new dyadic vectors.
  All outputs matched independent exact directed-operation simulation. A separate
  Machin-pi/series oracle checked nine samples per bounded interval, independent
  of the runtime pi bracket and greedy choices. All 134 tested narrow cases had
  width below 0.5; the maximum tested bounded point width was
  3.0241384796125814e-05. At x = 1,000,000 the observed result was
  [-0.3499936502722049, -0.34999350187179934], width 1.4840040557517753e-07.
- Huge inputs, a wide interval, unsupported representations and environment
  restoration passed. Lean controls cover coefficient generation, failure,
  skipped shifts and deliberately unhelpful period selection. The new fixture
  audits five declarations. These are empirical controls, not a universal
  native-refinement or accuracy theorem.
- An initial oracle run was stopped because uncompressed Machin rational
  denominators made its series evaluation unnecessarily expensive. Exact
  outward compression to 160-bit dyadics retained containment and made the
  independent oracle practical. The complete native suite was then rerun on
  the final shared-program implementation and passed.
- Local proof/specification review checked integer witnesses under inexact
  doubling, both shift signs, residual witnesses, failure propagation and
  composition with the previous global fallback. Selection correctness is
  deliberately not needed for soundness. No new FP assumptions were introduced.
- Source correspondence remains Tupper §3.1.5's interval-periodicity principle,
  not the fractional-part formula or high-precision full-range reduction.
  Adapter C, compiler flags, toolchain, dependency pins and licenses are unchanged.
  No hosted CI was added. Lean 4.19.0, pinned mathlib, GCC 14.2.0 and leanc
  Clang 15.0.1 remain the qualification environment.

See [algorithm, source comparison and limitations](HARDWARE_SINE_DYADIC.md).

Final full `./check.sh`: **21 tests passed in 232.377 seconds**, no skips,
including both audit passes, 94 registered library roots, 35 fresh semantic
fixtures, negative audit enforcement and the explicit pinned C API checkout
comparison. All 233 local Markdown links and `git diff --check` passed.

## Certified split pi and deferred sine corrections (2026-11-11)

Base: merged GIA #7, `1ba072376faa2d9ebe0b5496d587673a7ae99795`.
The merge tree was verified identical to qualified head
`3fbf6bb6d38b10a2ff79d5a97ea3500a35dcbcca`; no hosted checks were configured.

- The full build accepted 764 named checks and 1,469 namespace declarations.
  New proofs establish the tail bounds/width, decoded tail enclosure, split
  state invariant, and complete generated-coefficient program. No new axioms
  or floating-point contract assumptions were introduced.
- Final complete native suite passed all old vectors plus 138 split/unsplit
  comparisons at the same 40-level search depth. Exact directed-operation
  simulation checked both paths. Independent Machin-pi bounds checked the
  actual tail constants and nine analytic samples per bounded interval.
  All 134 tested narrow cases had width below 0.5. Huge-input fallback,
  unsupported inputs and environment restoration passed.
- At x = 10^12, the split output was
  [-0.6112491950731197, -0.611238638566634], width 1.0556506485737138e-05.
  The unsplit 40-level comparison width was 0.00012243988747917545.
  These observations isolate representation/correction handling at equal
  search depth; they do not imply universal accuracy or success guarantees.
- The new independent Lean fixture audits six declarations: multiple
  corrections, skipped shifts, correction/final-subtraction failures,
  dropping-tail counterexample and more-than-40,000-fold pi-width comparison.
- Local specification review checked the common integer witness in both
  products, the sin(x-y) state invariant, arbitrary selector soundness,
  failure propagation and zero-correction initialization. No assumption of
  exact cancellation, error-free transforms, FMA or integer conversion is used.
- Tupper §3.1.5 supplies the high-precision/interval-reduction motivation.
  The deferred split accumulator is our construction, not a transcription
  of his fractional-part algorithm. The actual pi precision is limited by
  pinned mathlib's proved twenty-decimal bounds, not full double-double precision.
- Adapter C, compiler flags, toolchain, dependency pins and licenses are
  unchanged. No hosted CI was added. Lean 4.19.0, pinned mathlib, GCC 14.2.0
  and leanc Clang 15.0.1 remain the qualification environment.

See [construction, assumptions and limits](HARDWARE_SINE_SPLIT_PI.md).

Final complete `./check.sh`: **21 tests passed in 248.449 seconds**, no skips,
including both audit passes, 97 registered library roots, all 36 fresh semantic
fixtures, negative axiom controls and the explicit pinned C API comparison.
All 237 local Markdown links and `git diff --check` passed.

## Smaller-angle kernels and safe sine refinement (2026-11-11)

Base: merged GIA #8, `278fbe0c65098ab745956b7ae0d9142430f58a9e`.
Its tree was verified identical to qualified head
`072364319f11283c1c3c17ef30db542ca36088c4`; no hosted checks were configured.

- The final native suite passed every previous vector plus 138 new comparisons
  at unchanged split-pi constants and period-search depth. Exact directed
  simulation and the independent Machin-pi/series oracle passed. Sixty of the
  67 bounded point inputs improved strictly, and no final output widened.
- At x = 10^12 the final result was
  [-0.6112387047008164, -0.6112387012771158], width 3.4237006563131445e-09,
  versus the previous split width 1.0556506485737138e-05. This is measured
  improvement, not a universal accuracy guarantee or correct-rounding theorem.
- An initial integration before quadrant reduction improved only 38 of the
  67 points and failed the intended improvement-count control. Halving was
  moved inside the existing quadrant kernels, where ideal arguments are at
  most 1 before three halvings. The superseded full-check run was stopped;
  qualification below is a fresh complete run on the final integration.
- Wide-interval dependency is a real counterexample to uniform raw improvement.
  The final regression uses [-3/4,3/4], where raw reconstruction widens the
  previous result. The proved intersection retains the old enclosure exactly.
  Failure/zero-depth controls, unsupported inputs, huge fallbacks and hardware
  environment restoration passed. Both paths are evaluated; no speedup claimed.
- Lean proves both double-angle outputs with one real witness, their projections,
  refinement soundness and reusable intersection subset preservation. The new
  fixture audits six declarations, including exact real reconstruction and
  failed/wider/tighter refinement. No exact-halving or cancellation assumption,
  FMA, libm or new FP contract was added.
- Local specification review checked shared witnesses, division at denominator
  2, actual reconstruction order, old-result preservation and composition with
  existing quadrant, period and split-reduction proofs. This local review and
  independent oracles do not replace human review or compiled-code verification.
- The construction is an extension motivated by Tupper §3.1.6's small-angle
  approximation/reduction method, not a claimed verbatim thesis algorithm.
  Twenty-decimal pi, operation rounding and approximation error remain limits.
  Adapter C, compiler flags, toolchain, pins and licenses are unchanged;
  no hosted CI added. Lean 4.19.0, pinned mathlib, GCC 14.2.0 and leanc
  Clang 15.0.1 remain the qualification environment.

See [construction, costs and limits](HARDWARE_SINE_HALVING.md).

Final complete `./check.sh`: **21 tests passed in 276.240 seconds**, no skips.
Both audit passes accepted 769 named checks and 1,482 namespace declarations
with the standard allowlist. All 99 library roots, 37 fresh semantic fixtures,
negative audit controls and the pinned C API checkout comparison passed.
All 240 local Markdown links and `git diff --check` passed.

## Hardware affine forms — 2026-11-12

Base: merged main `b3ff033fd37c08bdd6d76bc6a759c59116f9d64c` (PR #9).
This is a separate shared-parameter arithmetic milestone, not further sine work.

- Proved addition, subtraction and common-scalar multiplication enclosure,
  the full existing `LinearInterval` semantic bridge, the exact affine bridge,
  convex endpoint containment and hull enclosure on [0,1].
- Native `./hardware/check.sh` passed. The new independent exact-rational oracle
  checked **102** finite binary64 operation results, all endpoint witnesses at
  five shared parameters, and exact directed endpoint rounding. Runtime uses
  hardware arithmetic; rational arithmetic is confined to the independent test.
- Cancellation control: `(2+t)−(1+t)` returned endpoint bounds `[1,1]`, whereas
  ordinary hull subtraction returned `[0,2]`. A separately rounded input
  self-subtraction retained nonzero uncertainty. Negative/zero/subnormal scalars,
  malformed/nonfinite inputs, nonfinite scalar, and overflow after a successful
  first endpoint were exercised.
- All prior native suites passed: primitive arithmetic, square root, environment
  restoration, sine Taylor/endpoints, period/quadrant/global/dyadic/split-pi and
  smaller-angle oracles. Adapter disassembly retained `addsd`, `subsd`, `mulsd`,
  `divsd`, `sqrtsd`; no external sqrt call was introduced.
- Local specification review compared the repository thesis PDF, printed pp.28–29,
  to pointwise witnesses and the unit-parameter hull restriction; checked both
  endpoint failure paths, the common scalar and primitive-contract composition.
  This review and independent numerical oracles are not an independent human
  proof review or compiler/hardware verification.
- Adapter C, toolchain, dependency pins, licenses and compiler flags are unchanged.
  No new FP assumptions or axioms, hosted CI, or source-library dependency.
  Qualification uses Lean 4.19.0, pinned mathlib, GCC 14.2.0 and leanc Clang 15.0.1.
- Documentation links and `git diff --check` passed (429 local Markdown links).

See [scope and source correspondence](HARDWARE_AFFINE.md).

Final complete `./check.sh`: **21 tests passed in 297.686 seconds**, no skips.
Both audit passes accepted **776 named checks** and **1,495 namespace declarations**
using the standard allowlist (`propext`, `Classical.choice`, `Quot.sound`). All
**102 library roots**, **38 fresh semantic fixtures**, negative audit controls
and the explicitly supplied pinned C API checkout comparison passed. Full logs
were retained in the cloud workspace as `gia-affine-full.log` and
`gia-affine-native.log`; this receipt records their qualified results.

## Hardware shared-parameter multiplication — 2026-11-13

Base: merged main `ce041d26c969c38e0af16cc7f91a13b97237680f` (PR #10).

- Added a shared pure/IO program that returns a composable affine form by
  enclosing the quadratic chord residual with directed subtraction and
  multiplication. The proof covers full pointwise uncertain-endpoint semantics,
  with one shared parameter in [0,1], and composes with the existing hull theorem.
- Native `./hardware/check.sh` passed, including every prior arithmetic,
  square-root, affine and trigonometric suite. No existing algorithm changed.
- New independent oracle: **64 products and 64 repeated-product compositions**
  matched exact directed rational simulation. Exact quadratic-extrema checks
  verified both affine output bounds continuously over [0,1] for all 16 endpoint
  witness combinations per pair. Compositions were additionally sampled at five
  shared parameters. Runtime remains hardware binary64; rational arithmetic is
  test-only.
- `t(1−t)` produced exact range hull `[0,1/4]`, compared with ordinary `[0,1]`:
  four times narrower, 75% width reduction. Of 64 pairs, **32** hulls were tighter,
  **20** wider and **12** equal. No universal precision improvement is claimed.
- Native controls passed for invalid/nonfinite inputs on either side, subnormal
  and rounded/uncertain mixed-sign inputs, endpoint product overflow, slope
  overflow despite a mathematically zero product, and injected failure at each
  of eight operations with exact short-circuit counts.
- Local specification review checked the same-parameter and same-residual
  witnesses, the unit-domain restriction, full uncertain semantics and repeated
  composition. Source review visually checked the authorized repository PDF,
  printed p.30, against the existing §§2.9.3/2.9.5 concordance. The construction
  is derived, not a claim to reproduce a particular chapter-3 algorithm or the
  full extended-real quadratic interval system. Independent numerical oracles
  and local review do not replace independent human proof review.
- No new FP assumptions or axioms. Adapter C, compiler flags, toolchain, pins and
  licenses unchanged; no hosted CI. Lean 4.19.0, pinned mathlib, GCC 14.2.0 and
  leanc Clang 15.0.1 remain the qualification environment.

See [construction and limitations](HARDWARE_AFFINE_PRODUCT.md).

Final complete `./check.sh`: **21 tests passed in 301.649 seconds**, no skips.
Both audit passes accepted **780 named checks** and **1,500 namespace declarations**
under the standard allowlist (`propext`, `Classical.choice`, `Quot.sound`). All
**104 library roots**, **39 fresh semantic fixtures**, negative audit controls
and the explicit pinned C API checkout comparison passed. All **443 local
Markdown links** and `git diff --check` passed. Full logs are retained locally as
`/workspace/gia-affine-product-full.log` and
`/workspace/gia-affine-product-native.log`; the results are recorded here so
review does not depend on access to the executor.

## Dual-track hardware polynomial evaluation — 2026-11-16

Base: merged main `8906100577838419c25674a896b3769cd8251685` (PR #11).
Prepared locally; publication is not part of this milestone authorization.

- One generic traversal evaluates finite one-variable polynomial syntax with
  ordinary intervals and shared-parameter affine forms. Root combination uses
  the existing intersection code, independent-track fallback, both-failed
  unknown and explicit contradictory-output conflict.
- Proved generic compositional enclosure, both backend instantiations, coherent
  variable seeding and full input-interval coverage (including singletons),
  constant lifting, combined enclosure, common-value
  conflict impossibility, and successful ordinary-track survival with semantic
  subset/non-widening of the final result. The fresh integrated fixture connects
  expression semantics through both backends and root intersection.
- Focused Lean build and new fixture audit passed. The first full audit rejected
  a compiler-generated opaque specialization declaration. Marking the shared
  traversal `@[nospecialize]` removed it; the focused namespace audit then
  accepted all 39 then-present declarations without changing the allowlist. Native
  qualification and timing were repeated after this compiler-policy change,
  with no concurrent Lean compilation during measurement. All
  prior primitive, affine, square-root and trigonometric suites remained passing.
- Independent exact-rational oracle checked **66** expressions/input combinations,
  both complete directed-operation tracks and the merge result, plus nine real
  semantic samples per successful result. Availability: **44 both**, **1 ordinary
  only**, **3 affine only**, **18 unknown**. A separate native synthetic conflict
  is explicitly rejected instead of falling back. Both overflow survival
  directions, invalid leaves, shared boundary and both-failure controls pass.
- On [0,1], combined widths: `x*(1-x)` **0.25** (ordinary **1**), `x*x` **1**
  (affine alone **1.25**), `x-x` **0** (ordinary **2**), and nested
  `x*(1-x)*(1+x)` **0.5625** (ordinary **2**, affine **0.625**).
- Timing method: same ASTs/input, 100 warmups, five alternating paired trials of
  1,000 evaluations/path, `IO.monoNanosNow`, no timed-loop printing, success
  checks retained. Final cloud x86_64 Xeon Platinum 8573C medians in ns/evaluation:
  bubble **5280.8 / 24662.4** (ordinary/combined, **4.670×**); square
  **3415.6 / 18925.6** (**5.541×**); nested cubic **8755.9 / 48378.7** (**5.525×**).
  Host scheduling remains uncontrolled; no speedup or portable performance claim.
- Local specification review checked common real/parameter witnesses, constant
  interpretation, structural induction, both fallback directions, conflict
  handling and successful-ordinary subset inclusion. Independent numerical
  oracles supplement the proof; no separate human or agent review is claimed.
- No new FP assumption or axiom. Adapter C, compiler flags, toolchain, pins and
  licenses unchanged; no hosted CI. Lean 4.19.0, pinned mathlib, GCC 14.2.0 and
  leanc Clang 15.0.1; no C implementation or IO/compiler/hardware refinement proof.

See [scope, source correspondence and measurement method](HARDWARE_EVALUATOR.md).

Final complete `./check.sh`: **21 tests passed in 265.275 seconds**, no skips.
Both audit passes accepted **791 named checks** and **1,540 namespace declarations**
under the unchanged standard allowlist (`propext`, `Classical.choice`, `Quot.sound`).
All **106 library roots**, **40 fresh semantic fixtures**, negative controls and
explicit pinned C API comparison passed. The final whole-input coverage proof
was added after an earlier passing full run and is included in this final run.
It changes no executable path; native results and timings above are from the
final `@[nospecialize]` runtime. **458 local Markdown links** and
`git diff --check` passed. Final logs are retained at
`/workspace/gia-evaluator-final.log` and
`/workspace/gia-evaluator-native-qualified.log`. These receipts provide the
results without requiring access to the executor.

## 2026-11-19 — finite convex/concave endpoint chords

Local branch `proof/convex-affine-chords` starts directly from merged main
`de4e1a2fe5d3a586c82d173f0aa4b5acf7239313`, independently of guarded-division PR #13.
No publication, renderer integration or native-path change is included.

- The original graphing repository thesis PDF was visually checked at PDF pages
  94–96 (printed 78–80): §3.3.10's upper chord and endpoint optimality argument,
  §3.3.12's lower-bound dual, and §3.3.14's cubic example. Source SHA-256:
  `bbee0580e763bf793f04a28fc7cac98bd5de1dffc452f5c3e7463f0d42fbecfb`.
  The PDF confirms the lower cubic branch concave and upper branch convex;
  Markdown curvature annotations are not relied upon.
- Focused `lake build EndpointChords` and fresh `tests/EndpointChords.lean` passed.
  The fixture namespace audited **12 declarations**. The local pinned mathlib
  `Analysis.Convex.Mul` dependency was built from source already present; no
  download, package change or new assumption was needed.
- Complete `./check.sh` passed: **21 tests in 253.158 seconds**, no skips;
  **807 named audits**, **1,563 namespace declarations**, **107 library roots**,
  **41 fresh semantic fixtures**, negative audit controls and the explicit pinned
  C API comparison (`RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal`).
  The axiom allowlist remains `propext`, `Classical.choice`, `Quot.sound`.
- Local proof/specification review checked endpoint inclusion, nonnegative
  interpolation weights, the division-free singleton branch, pointwise affine
  optimality over every point of the interval, and sound outward certificates
  without optimality. The cubic enclosure uses proved branch curvature, the
  general chord results and cube monotonicity. Controls reject extrapolation and
  the wrong bound direction, demonstrate outward slack, and check cubic endpoint
  sharpness and interior slack. No separate human or agent review is claimed.
- Native sources, hardware contracts, compiler flags, toolchain, dependency pins,
  axiom policy and licenses are unchanged. No new FP assumptions or axioms. The
  native suite was not rerun: this milestone adds only real mathematical proofs
  and semantic fixtures, with no executable native path change. No hosted CI.
  **466 local Markdown links** and `git diff --check` passed.

See [scope, exact hypotheses and source correspondence](ENDPOINT_CHORDS.md).
Full log: `/workspace/gia-endpoint-chords-full.log`. Subsequent changes only add
this validation receipt; the complete proof and fixture files were in the run.

## 2026-11-17 — local guarded hardware quotient composition

Based on evaluator commit `05b5f32ae1db36f3efc8678928437e9146c8e746`
(reviewed separately in draft GIA PR #12), branch
`proof/hardware-guarded-quotients`. This increment is prepared locally only.

- Focused `lake build HardwareQuotient` passed. The new semantic fixture passed
  with **14** audited declarations; the focused quotient namespace audit passed
  with **40** declarations. The fixture proves the pole undefined at its midpoint
  and defined elsewhere, conservative zero guards, fallback/conflict behavior,
  and that a certified evaluation at the pole must return unknown.
- Complete `./check.sh` passed: **21 tests in 313.960 seconds**, no skips.
  The full audits accepted **803 named checks** and **1,580 namespace declarations**
  under the unchanged `propext`, `Classical.choice`, `Quot.sound` allowlist.
  All **108 library roots**, **41 fresh semantic fixtures**, audit negative controls,
  and the explicit pinned C API comparison passed. The comparison used
  `RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal`.
- Complete `./hardware/check.sh` passed, including all existing primitive,
  square-root, sine, affine and evaluator suites. The new independent directed
  exact-rational oracle checked **84** expression/input cases: **42** ordinary
  successes preserved without widening, **55** refined successes and **29**
  unknown results. Each successful result was checked against defined real
  rational semantics at **17** sample points. Native synthetic controls confirmed
  propagation of child conflicts and rejection of disjoint operation outputs.
- On [0,1], `1/(1/2-t(1-t))` returned **[2,4]**, while its naive ordinary path
  remained unknown; the negative-denominator control returned **[-4,-2]**.
  `1/(1/2-t)` remained unknown. Repeated safe quotients subtract to **[-2,2]**,
  explicitly demonstrating that quotient correlation is not retained. Nested
  quotients/arithmetic, zero endpoints/singletons, overflow and both fallback
  directions passed. This milestone makes no runtime optimization claim.
- Local specification/diff review checked single-valued partial semantics,
  definedness construction at quotient nodes, per-point polynomial leaf premises,
  ordinary survival, contradiction handling and the shared implementation path.
  The numerical oracle is independent of native evaluation; no separate human
  or agent review is claimed. The enlarged native harness was split into
  `QuotientNative.check` and `checkExisting` after hitting elaborator recursion
  depth, without changing the old checks or raising the recursion limit.
- No new FP assumption or axiom; adapter C, compiler flags, toolchain, pins,
  audit policy and licenses unchanged. Lean 4.19.0, pinned mathlib, GCC 14.2.0,
  leanc Clang 15.0.1. No IO/compiler/hardware or C implementation verification.
  **472 local Markdown links** and `git diff --check` passed. No hosted CI.

See [scope and source correspondence](HARDWARE_GUARDED_QUOTIENT.md).
Full/native logs: `/workspace/gia-quotient-full.log` and
`/workspace/gia-quotient-native.log`. The successful full run includes the final
proof and executable files; subsequent edits only add this documentation receipt.

## 2026-11-19 — guarded quotient rebase and publication qualification

Evaluator PR #12 was squash-merged as
`de4e1a2fe5d3a586c82d173f0aa4b5acf7239313`. Its tree
`174dd6d544e9338986b4309b3b2824061f1a02d1` exactly matches the qualified evaluator
head `05b5f32ae1db36f3efc8678928437e9146c8e746`. The original local guarded-division
commit `92baac32e2bd254ab156a0d9254ce6a32f6ba451` rebased cleanly onto that main;
proof, runtime and test files remain byte-for-byte identical to that qualification.
Only publication framing and this appended receipt were updated afterward.

- Complete `./check.sh` passed again: **21 tests in 239.929 seconds**, no skips;
  **803 named audits**, **1,580 namespace declarations**, **108 library roots**,
  **41 fresh semantic fixtures**, all rejection controls and explicit pinned C API
  comparison. Both full audit passes retained the existing allowlist.
- Complete `./hardware/check.sh` passed again, including prior primitive,
  transcendental, affine and evaluator checks and all **84** quotient cases:
  **42** ordinary successes preserved, **55** refined successes, **29** unknown.
  Independent directed and partial-semantic oracles, [2,4] acceptance, genuine
  pole, correlation-loss and conflict/fallback controls all passed.
- **472 local Markdown links** and `git diff --check` passed. The 14-file review
  diff is confined to quotient composition and supporting qualification/docs.
  Adapter C, compiler flags, toolchain, dependency pins, axiom policy and license
  files are unchanged. No thesis PDFs, caches, key files or hosted workflows are
  introduced. No new FP assumptions, merge of this change, or hosted CI trigger.

Logs: `/workspace/gia-quotient-rebased-full.log` and
`/workspace/gia-quotient-rebased-native.log`. This receipt supplements rather than
rewrites the November 17 local-only qualification above. The executable code was
unchanged after these runs; subsequent edits only record publication readiness.

## 2026-11-19 — local reconciliation of guarded division with merged chords

Branch `reconcile/guarded-division-on-chords` applies guarded-division PR #13's
remote head `a3ad540476f9d8d23d46669d3e07c2cdf234bc72` to merged chord main
`e05f18c0c8e153023dc03467eb9cbd0a4ac5e34d`. This is local preparation only:
no push, PR update or merge. The separate tangent branch remains untouched at
`f03d117f9335c1dbf5a9fdfe922066b28e61bf2b` and is not included in this tree.

Six shared files conflicted, all because both milestones added material in the
same locations. Resolutions retain both sides:

- `Audit.lean`: both imports and both named audit lists, followed by the common
  namespace audit. This was essential to retain enforcement for both modules.
- `lakefile.toml`: all three additional libraries, with separate valid table
  headers and no duplicate registrations (109 total roots).
- `tests/test_project_integration.py`: both fresh semantic fixture registrations.
- `README.md`, `THESIS_CONCORDANCE.md`, `VALIDATION.md`: both descriptions,
  scope/source qualifications and historical validation receipts, unchanged.

There were no conflicts in mathematical proofs, runtime algorithms or independent
fixtures. Blob comparisons confirm both milestones' proof and fixture files
match their respective qualified inputs; the native code and quotient oracle
match #13 exactly. Line-preservation checks confirmed that every substantive line
from both versions of the shared audit, fixture registry and documentation files
was retained. An initial overbroad conflict-marker replacement accidentally
truncated trailing text; diff review caught it and the initial gate failed.
The resolution was rebuilt from the original three-way inputs, checked line by
line for preservation, then the full qualification below was restarted.

- Complete `./check.sh`: **21 tests in 245.940 seconds**, no skips;
  **819 named audits**, **1,603 namespace declarations**, **109 library roots**,
  **42 fresh semantic fixtures**, rejection controls and explicit pinned C API
  comparison passed. No changes to the axiom allowlist.
- Complete `./hardware/check.sh` passed, including all existing suites and the
  **84 quotient cases**: **42 ordinary successes preserved**, **55 refined
  successes**, **29 unknown**. Independent oracles confirmed [2,4] acceptance,
  genuine pole, partial-domain samples and the [-2,2] correlation-loss control.
- **480 local Markdown links** and diff checks passed. No new FP assumptions,
  adapter/toolchain/license changes, hosted CI or inclusion of tangent work.
  Local resolution review and automated preservation checks completed; no
  separate human or agent review is claimed.

Final qualification logs: `/workspace/gia-reconcile13-final-full.log` and
`/workspace/gia-reconcile13-native.log`. The earlier failed run is retained at
`/workspace/gia-reconcile13-full.log`. Subsequent edits only append this receipt.

## 2026-11-19 — local finite-domain tangent foundation

Chord PR #14 was verified at qualified head
`b50ac96f59d913d6b1efc637cb8959172ddc6934` against unchanged main, then merged as
`e05f18c0c8e153023dc03467eb9cbd0a4ac5e34d`. The merged tree
`c570e7f7d026cc8d8534415a5b9705fce4b0fc43` exactly matches the qualified chord tree.
This local branch `proof/finite-tangent-bounds` starts at that merge; guarded
quotient PR #13 and its head were not changed. No tangent publication is included.

- Rechecked the existing source PDF at printed p.79 / PDF page 95, §3.3.11:
  the differentiable construction matches value and derivative at the contact.
  The weighted midpoint-optimality and finite-secant/discrete-neighbor claims
  remain outside this milestone. Source checksum is recorded in the chord receipt.
- Focused `lake build TangentBounds` passed. Fresh semantic fixtures audit
  **10 declarations**: square/chord sandwich, concave upper dual, endpoint contact,
  singleton, outward endpoint pair, crossing tangents and invalid one-direction
  slope-rounding controls. An initially missing derivative-power import was
  corrected; the enforced audit rejected the failed fixture before that correction.
- Complete `./check.sh` passed: **21 tests in 255.487 seconds**, no skips;
  **816 named audits**, **1,573 namespace declarations**, **108 library roots**,
  **42 fresh semantic fixtures**, audit rejection controls and the explicit
  pinned C API comparison (`RELGRAPH_CHECKOUT=/workspace/gia-followup/relgraph-removal`).
  Both audit passes use the unchanged `propext`, `Classical.choice`, `Quot.sound`
  allowlist. Final fixture formatting/imports were included in the complete run.
- Local source/proof review checked both signs of the secant displacement,
  within-domain derivatives at endpoints, equality at the contact and singleton,
  shared-parameter tangent/chord composition, and outward endpoint certificates.
  The counterexamples rule out unproved pointwise tangent optimality and naive
  derivative rounding. No separate human or agent review is claimed.
- **475 local Markdown links** and `git diff --check` passed. Native sources,
  hardware contracts, compiler flags, toolchain, dependency pins, licenses and
  axiom policy are unchanged. No new FP assumption, axiom, renderer integration,
  hardware implementation claim or hosted CI. Native suite not rerun because no
  executable native path changed.

See [source scope and theorem assumptions](TANGENT_BOUNDS.md).
Complete log: `/workspace/gia-tangent-full.log`. Subsequent edits only add this
receipt; all proof and semantic fixture content was included in the full run.

## 2026-11-19 — tangent PR readiness on guarded-division main

Local branch `readiness/tangent-on-guarded-main` applies the original tangent
milestone `f03d117f9335c1dbf5a9fdfe922066b28e61bf2b` to current main
`b624d5b596f88bd1e080f42573a0f92ded82aef4`. The original
`proof/finite-tangent-bounds` branch is preserved unchanged. No push, PR creation
or merge is part of this readiness check.

Five shared files had additive conflicts: `Audit.lean`, `README.md`,
`THESIS_CONCORDANCE.md`, `VALIDATION.md` and `lakefile.toml`. Both sides' imports,
audit lists, library roots, documentation and historical receipts were retained.
The fixture registration merged automatically. Explicit line-preservation checks
confirmed both inputs' substantive shared-file content remains. There are 110
unique library roots and both milestones' independent fixtures remain registered.
Tangent proofs, fixture and scope guide are byte-for-byte identical to the original
qualified milestone. Chord/quotient proofs, their fixtures and native code match
main exactly. The nine-file diff contains only the tangent milestone and receipts.

- Complete `./check.sh` passed on the combined tree: **21 tests in 253.534 seconds**,
  no skips; **828 named audits**, **1,613 namespace declarations**, **110 library
  roots**, **43 fresh semantic fixtures**, audit rejection controls and explicit
  pinned C API comparison. Both audit passes retained the unchanged allowlist.
- Complete `./hardware/check.sh` passed, including primitive, square-root,
  trigonometric, affine, evaluator and all **84 guarded-quotient cases**. The
  quotient oracle again reports **42 ordinary successes preserved**, **55 refined
  successes**, **29 unknown**, with [2,4] acceptance, genuine pole and correlation
  loss controls passing. No native implementation changes were needed.
- **489 local Markdown links** and diff checks passed. No new FP assumptions,
  axiom-policy/toolchain/dependency/license changes or hosted CI. Local integration
  and scope review completed; no separate human/agent review is claimed.

Readiness is for the documented finite-domain tangent theorem and its dual,
endpoint/singleton behavior, outward endpoint certificates and chord composition.
It does not add a hardware derivative implementation or prove weighted optimal
contact selection, finite-secant/discrete-neighbor bounds or pointwise optimality
among all tangents. These remain explicit scope limitations, not failed checks.

Logs: `/workspace/gia-tangent-readiness-full.log` and
`/workspace/gia-tangent-readiness-native.log`. Only this receipt was added after
the successful complete runs; proof, native and fixture files are unchanged.

## 2026-11-19 — portable unary affine propagation

Local milestone on merged tangent main
`afb77070f210275b349d8d64f2c693ef6b6e53bc`, branch
`proof/affine-unary-propagation`. No push, PR creation or merge.

- Focused `lake build AffineUnary` and `lake env lean tests/AffineUnary.lean`
  passed; the new fixture audits 34 theorem/axiom declarations.
- Complete `./check.sh` passed: **21 tests in 264.203 seconds**, no skips,
  **838 named audits**, **1,629 namespace declarations**, **111 library roots**,
  and **44 fresh semantic fixtures**. Both audit passes retain the unchanged
  `propext`, `Classical.choice`, `Quot.sound` allowlist. Rejection controls and
  explicit pinned C API comparison passed with `RELGRAPH_CHECKOUT` supplied.
- Local proof/source review checked signed affine propagation, all contained
  witnesses, ordinary non-widening, nested composition, unchanged-domain totality,
  external holes and the partial reciprocal counterexample. No independent
  human/agent review is claimed. Original PDF printed p.79 was re-inspected;
  this is derived composition, not a full generalized unary chart formalization.
- **500 local Markdown links** and `git diff --check` passed. Hardware/native
  sources, existing hardware proof contracts, toolchain/dependency pins and audit
  policy are unchanged. No native execution path changed, so the native suite was
  not rerun. No hosted CI or additional floating-point assumptions.

The example's width comparison (1/8 versus 3/4 at the midpoint) is an exact
semantic fixture, not a hardware or speed measurement. Whole-hull selection is
conservative and may discard local improvements. See [scope](AFFINE_UNARY.md).
Full gate log: `/workspace/gia-affine-unary-full.log`. Only documentation and this
receipt were added after launching the complete gate; mathematical code and test
registration were included in the successful run.

## 2026-11-19 — unary propagation integrated after platform qualification

The unary milestone applied without conflicts to merged platform PR #16 at
`31d13c238a2571cf15e657d4c492504a29d10444`. Mathematical source and fixtures are
unchanged from the preceding unary receipt; both milestones are retained.

- Complete `./check.sh`: **29 tests in 257.558 seconds**, no skips; **838 named
  audits**, **1,629 namespace declarations**, **111 library roots**, **44 fresh
  semantic fixtures**, native-oracle negative controls and pinned C API comparison.
- Complete Linux x86 `./hardware/check.sh`: passed through the actual Lean FFI,
  including **59,520 shared-core calls**, fault/instruction controls, all existing
  trigonometric and affine suites, 66 dual-evaluator and 84 guarded-quotient cases.
- Focused independent source review found no blocking issue. Whole-hull totality
  and conservative selection remain explicit limitations. No new FP assumptions.
- **502 local Markdown links** and diff checks passed. Hardware, native contracts,
  dependency pins and axiom policy are unchanged from merged #16. The Mac
  end-to-end Lean/FFI path remains unqualified; this run is Linux x86 evidence.

Only this documentation receipt was added after validation. No hosted CI was
introduced or manually dispatched.

## 2026-11-19 — pure binary64 word decoding

Local foundation milestone based on merged #17 main
`c095880d4cda35d1c862dad450b00cb1a32eaf2b`, branch `proof/binary64-decoder`.
No push or PR publication is part of this qualification.

- Focused `lake build Binary64` and `lake env lean tests/Binary64.lean` passed;
  the new fixture audits **12 theorem/axiom declarations**. Four exact raw-word
  decoding equalities and direct pi/tail enclosure instantiations are kernel
  checked without native evaluation.
- Complete `./check.sh` passed: **29 tests in 252.800 seconds**, no skips;
  **849 named audits**, **1,645 namespace declarations**, **112 library roots**,
  **45 fresh semantic fixtures**, audit rejection controls, native-oracle negative
  controls and explicit pinned C API comparison. Both audit passes retain the
  unchanged `propext`, `Classical.choice`, `Quot.sound` allowlist.
- Local source/specification review checked the 52-bit fraction, 11-bit exponent,
  sign, 1023 bias, subnormal scaling, scaling branch boundary, both signs of zero
  and extreme finite values, all-ones-exponent rejection and oversized-input
  rejection. Fixtures exercise the normal transition and nonfinite payloads.
  No separate independent review is claimed.
- **514 local Markdown links** and diff checks passed. Hardware core, FFI, batching,
  AST semantics, dependency pins and audit policy are unchanged. The native suite
  was not rerun because no native execution path changed. No hosted CI or new FP
  assumption was introduced.

Native Float/ofBits/toBits correspondence remains trusted/empirical. Rational
arithmetic here is a pure proof/reference decoder, never the native hot path.
Only documentation was added after the complete gate began; mathematical source
and test registration were included in its successful run.

## 2026-11-19 — shared partial-real arithmetic, local qualification

Based on decoder merge `7d1c781272de10fa730ed7d69d67ffe19e5e311f`, local branch
`refactor/partial-real-arithmetic`. No publication of this refactor is included.

- Focused builds of `ConditionalArithmeticExamples` and `HardwareQuotient` pass.
  The new parity fixture passes with **16 audited theorem/axiom declarations**.
  It checks original constructor reductions, both dependent recursors and dependent
  patterns, cross-interface correspondence, and zero/nonzero quotient domains.
- The first downstream build exposed a simp-automation compatibility issue in an
  unchanged example. Shared unfolding attributes resolved it; no caller proof or
  evaluator algorithm was changed. The complete gate was rerun after this fix.
- Final complete `./check.sh`: **29 tests in 275.043 seconds**, no skips;
  **851 named audits**, **1,647 namespace declarations**, **113 library roots**,
  **46 fresh semantic fixtures**, rejection controls and explicit pinned C API
  comparison. Both audit passes use the unchanged allowlist.
- Complete Linux x86 `./hardware/check.sh` passes through the real Lean FFI:
  **59,520 shared-core calls**, instruction/fault controls, all prior native
  oracles, **66 dual-evaluator cases** and **84 guarded-quotient cases** (42
  ordinary successes preserved, 55 refined results, 29 unknown). Mac end-to-end
  Lean/FFI qualification is not asserted by these Linux runs.
- **522 local Markdown links** and diff checks pass. Local source/scope review
  confirms no AST/program, native core, batching, startup, rounding, dependency
  pin or axiom-policy change. Both public operation inductives are unchanged.
  No separate independent review of this refactor is claimed.

No new floating-point assumptions or hosted CI. Only this validation receipt was
added after the successful complete runs; proof and fixture content is unchanged.

## 2026-11-19 — independent directed scheduling, proof-only qualification

Local branch `proof/directed-scheduling`, based on post-#19 main
`3677ffc5c3a4882248a80f355fa0045086116ef5`. No push, PR or production adoption.

- `lake build DirectedScheduling` and its focused fixture pass. The fixture audits
  **16 theorem/axiom declarations**. The seven named module theorems establish
  indexed same-denotation routing/reassembly, observed-outcome assembly equality,
  all-slot failure propagation, conditional enclosure and environmental failure.
- Complete `./check.sh`: **29 tests in 263.210 seconds**, no skips;
  **858 named audits**, **1,676 namespace declarations**, **114 library roots**,
  **47 fresh semantic fixtures**, audit rejection controls and explicit pinned C
  API comparison. Both audit passes retain the unchanged allowlist.
- Fixtures cover all four arithmetic opcodes, all four directed addition outcomes,
  executed failure versus skipped slots, dependency boundaries, batch environment
  failure versus scalar availability, and counterexamples to inferring equality
  or availability from enclosure soundness alone.
- **528 local Markdown links** and diff checks pass. Local proof/scope review
  confirms exact equivalence is parametric over the same outcomes; the existing
  observed-pair contract is used only for enclosure. No independent review of
  this new module is claimed.

No C/FFI, AST, runtime, rounding or environment-management implementation changes.
The native suite and benchmark were not run: this is a pure proof model, not
qualification of a concrete fused executor. The deferred archive was not used.
Actual phase execution, buffer/slot correctness and native error/fenv behavior
still require refinement evidence. No new hardware assumption, axiom or hosted CI.
Only documentation was added after launching the successful full gate.

## 2026-11-19 — finite directed traversal after independent review

The earlier scheduling receipt above describes the original indexed model.
Independent semantic review identified its missing finite traversal layer. The
strengthened module now explicitly filters a finite slot enumeration by direction,
executes sequential stable-slot writes and proves their lookup/reassembly result.
A second independent review found no blocking defect in the strengthened model.

- Focused module build and fixture pass; **26 fixture theorem/axiom declarations**.
- Full `./check.sh` passes: **29 tests in 267.114 seconds**, no skips;
  **862 named audits**, **1,684 namespace declarations**, **114 library roots**,
  **47 fresh semantic fixtures**, audit rejection controls and pinned C inventory
  comparison. The axiom allowlist is unchanged.
- **528 local Markdown links** and `git diff --check` pass.
- Added direction-sensitive interleaved slots, repeated operands, failures in both
  phases and duplicate-slot controls. All four addition results remain required.

Finite scheduling equivalence is now proved, rather than assumed. Refinement of
an actual C executor, storage and environmental behavior remains outside scope.
No C integration, benchmark, runtime changes or new FP assumptions. The native
suite was not rerun for this proof-only change. This receipt is the only addition
following the successful full gate.

## 2026-11-19 — local integer-residue research foundation

Based on merged scheduling main `13eae8eb99af1033b37a16b374745c1a6af95a74`.
This separate milestone is local and pending independent review; it is not
published or adopted by an evaluator.

- `lake build IntegerResidue` and `lake env lean tests/IntegerResidue.lean` pass;
  the fixture audits **18 theorem/axiom declarations**.
- Complete `./check.sh` passes: **29 tests in 292.346 seconds**, no skips;
  **874 named audits**, **1,696 namespace declarations**, **115 library roots**,
  **48 fresh semantic fixtures**, rejection controls and explicit pinned C API
  comparison. The unchanged allowlist admits only the existing foundational
  axioms; no `sorry`, new axiom or `native_decide` was introduced.
- **534 local Markdown links** and `git diff --check` pass.
- Semantic controls prove the exact hull and parity exclusion, a real-valued
  falsifier, nonintegrality of one half, negative and closed-boundary cases,
  checked affine divisibility, composite residues and arbitrary external holes.

No C/FFI, AST, evaluator algorithm, renderer or widening changes. No new FP
assumptions. The native hardware suite and benchmarks were not run: this is a
pure mathematical certificate layer, not qualification of a native checker.
This validation receipt is the only addition after the successful full gate.

## 2026-11-19 — integer-residue independent semantic review

Independent read-only review of `b084f8c5a9da8992241f2357621739edc0336ac1`
found no blockers: same-value/domain use, strict closed-window boundaries,
integer provenance and the least-hull comparison are sound. Audit and fixture
registration were checked. The reviewer did not repeat the full gate.

The proof and tests are unchanged from the complete qualification above. Only
current documentation status and this receipt changed afterward. Local links
and diff checks pass; there is still no runtime or hardware integration.

## 2026-11-19 — local residue inference qualification

Independent branch from merged main `b89c7f6d406e82570ed69444455c31bf942cc44e`;
no dependency on parallel split-division work and no publication.

- Focused library build and fixture pass; **23 fixture theorem/axiom declarations**.
- Complete `./check.sh`: **29 tests in 385.156 seconds**, no skips;
  **878 named audits**, **1,730 namespace declarations**, **116 library roots**,
  **49 fresh semantic fixtures**, rejection controls and pinned API comparison.
  Unchanged axiom allowlist; no new axioms or `native_decide`.
- **540 local Markdown links** and diff checks pass. Documentation-only study
  details were added during the gate; proof/test contents remained fixed.
- Controls include the real-input falsifier, distinct terms and opaque branches,
  floor/scaling order, and undefined zero-times-floor-of-reciprocal at the pole.
- The local matched exact-arithmetic study reports limited applicability as
  described in RESIDUE_INFERENCE.md. It is not an application-prover, hardware or
  renderer benchmark, and its counting harness is not formally verified.

No C/native suite was run for this proof-only change. No rounding assumptions,
production AST/runtime changes, renderer integration or timing claims. This
receipt is the only change after the successful full gate. Independent review
is pending; the branch remains local.

## 2026-11-19 — residue inference publication preparation

Independent semantic review checked the exact proof diff and finite-image oracle.
The publication candidate keeps all proof/test content from the qualification
above, with documentation-only sanitation and current review status. Private
study aggregates and corpus inventory metadata are excluded, including from the
publication branch history. Public/derived control counts are distinguished from
unmeasured application efficacy. No proof or runtime behavior changed.

## 2026-11-19 — local split-quotient expression/enclosure bridge

Based on merged main `b89c7f6d406e82570ed69444455c31bf942cc44e`, independently
of the separate residue-inference branch. This milestone remains local for review.

- `lake build SplitQuotient` and `lake env lean tests/SplitQuotient.lean` pass;
  the focused fixture audits **19 theorem/axiom declarations**.
- Full `./check.sh`: **29 tests in 378.823 seconds**, no skips;
  **884 named audits**, **1,706 namespace declarations**, **116 library roots**,
  **49 fresh semantic fixtures**, audit rejection controls and explicit pinned
  C API inventory comparison. The axiom allowlist is unchanged.
- **545 local Markdown links** and `git diff --check` pass.
- Controls cover both denominator signs, zero-only empty domain, both zero-touching
  sides, closed attained tips, external holes, existing and nested expression
  semantics, and the difference between a ray enclosure and an exact image.
- For reciprocal on `[-2,1]`, the closed nonzero window `[1/4,3/4]` is excluded;
  every convex enclosure of the actual image contains `1/2` and therefore cannot
  exclude that window. Exact scalar image and arbitrary expression enclosure are
  separate theorems.

The original repository thesis PDF at printed pp.59–60 and paper PDF p.6 were
visually inspected. Documentation claims only that verified source correspondence,
not an unverified reciprocal-pseudocode transcription. No C/FFI, evaluator, AST,
renderer, rounding or widening implementation changed; no new FP assumption.
The native suite was not rerun for this proof-only module. This receipt is the
only addition after the successful complete gate.

## 2026-11-19 — split quotient qualification after residue integration

Merged sanitized main `cc68aba8e577d3626a0bc203b93361e23da9f42f` into the
reviewed split branch without rewriting history. Reconciliation commit
`fad9b8448fc0d891921bf946ed45eff5c95a9ecd` retains both modules and all imports,
audits, fixtures, Lake registrations and historical receipts. Independent review
confirmed the split proof and fixture are byte-identical to the reviewed versions
and the delta from main is limited to the split milestone. Documentation now
explicitly distinguishes one-sided bounds from exact-image iff theorems.

- Complete combined `./check.sh` passes: **29 tests in 414.963 seconds**, no skips;
  **888 named audits**, **1,740 namespace declarations**, **117 library roots**,
  **50 fresh semantic fixtures**, rejection controls and pinned API comparison.
- **551 local Markdown links** and diff checks pass.
- Public history contains the sanitized residue ancestry, without private corpus
  assets or private-study aggregates. No runtime, native, renderer, rounding
  assumption or widening changes. No hosted CI was triggered.

This receipt is the only addition after the successful combined gate.

## 2026-11-20 — pointwise ordinary/affine conjunction for square

Local proof/reference milestone based on main
`2fc1f622c50758c63fecdae138e94478211d7206`. The existing selector and evaluators
are unchanged. `AffineConjunction` retains available constraints at the same
parameter and value, composes existing affine addition, and proves sound square
plus affine propagation with a shared actual input witness and external domains.

- Focused library build and `lake env lean tests/AffineConjunction.lean` pass;
  the fixture audits **39 theorem/axiom declarations**.
- Complete `./check.sh` passes: **29 tests in 400.759 seconds**, no skips;
  **901 named audits**, **1,758 namespace declarations**, **118 library roots**,
  **51 fresh semantic fixtures**, audit rejection controls and the explicitly
  supplied pinned C API checkout comparison. The axiom allowlist is unchanged.
- **560 local Markdown links** and `git diff --check` pass.
- The exact normalized `[-1,1]` seed exercises the existing square candidate,
  selector and affine addition. The retained bounds exclude `[-3/2,-5/4]` for
  `x²+2*x`; the old result admits a spurious target member at `x=-1/2`.
  Five exact parameter queries certify **3/5** exclusions with the old bound and
  **5/5** with the conjunction. Counts and sufficient-query soundness are
  kernel-checked; these are not timing or renderer measurements.
- Controls preserve ordinary-only/affine-only fallback, both-unavailable unknown,
  explicit contradictory constraints, uncertain input witnesses and external
  holes. Enclosure membership is distinguished from actual value occurrence.

No new FP assumption, native/C/FFI, renderer, reciprocal or square-root change.
The native executable suite was not rerun for this portable proof-only change.
This is a local commit prepared for review, not a push or PR. Documentation was
clarified during the gate; this receipt was appended after it. Proof and test
sources did not change during or after the successful complete gate.

## 2026-11-20 — positive-domain conjunction and single-line obstruction

Supplement to local affine-conjunction commit
`d7d21229a8e0194ceffe55a75fe1b0b0a38db1f8`; the original strict regression remains.
The exact `[1/2,1]` seed uses actual hull multiplication, a supplied midpoint
tangent/chord through `AffineUnary.propagate`, and existing affine addition.
The ordinary channel excludes `1/5`; the shifted conjunction encloses
`x²-3*x/2+5/8` in `[1/16,1/8]`, with actual midpoint/right-endpoint witnesses.
A general theorem for real affine lower bounds proves the requested `13/16`
right-endpoint obstruction, hence a shifted lower bound at most `-1/16`, whenever
the line is sound for square and preserves the ordinary left-endpoint guarantee.

- Complete `./check.sh` passes on the final proof and fixture sources:
  **29 tests in 468.295 seconds**, no skips, **902 named audits**,
  **1,759 namespace declarations**, **118 library roots**, **51 fresh fixtures**,
  audit rejection controls and explicit pinned C API checkout comparison.
- Focused positive fixture passes, auditing **61 theorem/axiom declarations**.
- **561 local Markdown links** and diff checks pass.
- No new FP assumptions, runtime/native/renderer changes or line-selection
  algorithm. The native executable suite was not rerun for this proof-only
  supplement. Independent review and any publication remain separate actions.

The final proof/fixture sources were checked by the completed gate; this receipt
is its only subsequent source-tree addition. No branch was pushed or PR opened.

## 2026-11-20 — two-corner guarded division proof

Independent local milestone based on main
`2fc1f622c50758c63fecdae138e94478211d7206`, without the separate affine-conjunction
branch. Six sign rows select two operand pairs for ordered finite real intervals
whose denominator is strictly separated from zero. The proofs establish enclosure,
actual nonzero corner witnesses attaining both extrema, and equality with the
existing exact four-corner min/max. A conditional proof-side bridge uses the
existing division call/comparison contracts, decoded zero, and paired assembly;
it neither implements a native selector nor changes runtime behavior.

- Focused library build and fixture pass; **21 theorem/axiom declarations** audited
  in the fixture, including the real contract countermodels.
- Complete `./check.sh`: **29 tests in 416.772 seconds**, no skips;
  **903 named audits**, **1,756 namespace declarations**, **118 library roots**,
  **51 fresh semantic fixtures**, audit rejection controls and explicit pinned
  C API checkout comparison. The axiom allowlist is unchanged.
- **560 local Markdown links** and `git diff --check` pass.
- Controls cover the six rows, attained corners, zero endpoints/numerator,
  singleton denominators, crossing/touching/singleton-zero rejection, reversed
  intervals, decoded signed zeros, rejected intervals with defined quotients,
  selected-pair failure, and omitted-call failure/looseness under `CallSound`.
  For `[1,2]/[1,2]`, the omitted `(1,1)` call (not the selected `(1,2)` call)
  supplies the failure and width counterexamples.

No FP assumption, native/C/FFI, renderer, batching or widening change. No native
executable suite was rerun for this proof-only change. Independent review and any
publication remain separate; there was no push, PR or merge. This receipt is the
only addition after the complete gate. The square and division branches are
qualified separately; a later combined integration needs its own validation.

## Chapter 2 finite §2.10 certificate/evaluation tranche (2026-11-22)

Local branch `proof/chapter2-finite-demotion`, based on merged main
`dcda76958bc9b9523e5085c7f7e42483ea1697d9` (base tree
`c8a6ce6fffbcb109d8e7d6bb88a7112c17c032c6`). The separate observed-direction
refinement draft is not included. See [scope](FINITE_AFFINE_DEMOTION.md) and the
[Chapter 2 checklist](CHAPTER2_CHECKLIST.md).

- Pinned Lean 4.19.0 and existing pinned mathlib; `lake build FiniteAffineDemotion`
  and the fresh `tests/FiniteAffineDemotion.lean` run passed. Fixture namespace:
  27 theorem/axiom declarations.
- Complete local `./check.sh` passed: build, 924 named axiom audits, 1,782
  namespace declarations, and 29 Python tests in 256.217 seconds (no skips).
  Registry: 120 libraries and 53 independently run semantic fixtures. Audit
  rejection controls passed, including unlisted/custom/transitive axioms and
  `sorryAx` rejection.
- The pinned C API inventory comparison passed with an explicitly supplied
  `RELGRAPH_CHECKOUT`. No C source, API, adapter, or native caller changed.
- Executable Lean cold-path smoke check returned `true, false, false, false`
  for exact acceptance, infinity rejection, inward-lower rejection and
  oversized-word rejection. Kernel-checked persistent fixtures additionally
  cover strict outward acceptance, inward upper, NaN, negative zero, endpoints,
  an interior parameter, shared-witness composition and every unavailable stage.
- Local Markdown file targets and `git diff --check` passed. This receipt was
  appended after the full gate; no proof, fixture or registry changed afterward.
- No native executable suite, timing benchmark, hosted CI, native Float/raw-word
  refinement, or new floating-point assumption is claimed. This remains a finite
  proof-side certificate and conditional outward-evaluation milestone.

## 2026-11-22 — observed-outcome two-corner refinement (local)

Independent local follow-on based on the two-corner milestone
`5426879b1cef0145e86fabfa968f62900e718052`, without the square-conjunction branch.
The structural theorem compares actual four-corner min/max assembly with two
selected paired observations. A guarded wrapper retains finite input decoding,
interval order, nonzero guard, real-corner agreement and observed operand/result
associations. The weaker directional theorem requires only equality of decoded
used Down/Up observations, not whole-pair or raw-representation equality.
The directional transfer also preserves the proved quotient enclosure.

- Focused library build and fixture pass; **26 theorem/axiom declarations** audited
  in the fixture. Controls include changed unused pair sides, omitted-call failure,
  wrong-direction enclosure failure, a decoded-invalid unused input endpoint,
  and distinct abstract zero tags with equal real values.
- Complete `./check.sh`: **29 tests in 251.168 seconds**, no skips;
  **912 named audits**, **1,773 namespace declarations**, **119 library roots**,
  **52 fresh semantic fixtures**, rejection controls and explicit pinned API
  checkout comparison. No axiom-allowlist change.
- **567 local Markdown links** and diff checks pass.

These are proof/reference models, not native infinity/zero-sign or fenv tests.
Agreement of the decoded used observations is a conditional premise; it is not
inferred from independently conformant calls. Successful agreement entails new
paired-result availability, but does not certify their unused output sides or a
new backend's full CallSound contract. Production failure rules are untouched.
No new FP assumptions, runtime/native/C/FFI, renderer, batching or benchmark changes.
The native executable suite was not rerun. This follow-on has not been pushed or
opened as a PR. The complete gate checked the final proof/fixture sources; only
this qualification receipt was added afterward.

## Chapter 2 exact image hulls (2026-11-23)

Local proof-only branch `proof/chapter2-exact-image-hull`, based on merged main
`32f5d1c8366e08e155110e99d969a16fa12fd4f2`, tree
`c0e6eefad8d727d5260372bc2220b32559f485f2`. PRs #26 and #27 were integrated
before this work. Their combined qualification passed 29 tests in 283.453s,
933 named audits, 1,799 namespace declarations, 121 libraries, 54 fixtures,
621 local links and the pinned API comparison; actual merged main exactly
matched that qualified tree. No prior proof/fixture was changed by this milestone.

See [exact image-hull scope](EXACT_IMAGE_HULL.md) and the updated
[Chapter 2 checklist](CHAPTER2_CHECKLIST.md). Source §§2.7.3–2.8, printed
pp. 24–26 / PDF pp. 40–42, were visually checked in the existing source copy.

- Pinned Lean 4.19.0 / existing pinned mathlib: `lake build ExactImageHull`
  and fresh `lake env lean tests/ExactImageHull.lean` passed. The fixture audits
  31 theorem/axiom declarations.
- Full local `./check.sh` passed: build, 947 named axiom audits, 1,814 namespace
  declarations and 29 Python tests in 281.205 seconds (no skips). Registry:
  122 libraries and 55 fresh semantic fixtures. Audit-rejection controls passed.
- Explicit `RELGRAPH_CHECKOUT` comparison against the pinned C API inventory
  passed. No C, hardware, FFI, renderer or rounding contract changed.
- Open-image nonattainment, disconnected-image gaps, singleton/refinement,
  independent versus shared-input sums, guarded partial reciprocal values,
  loose rounding and observed-result/failure controls are kernel-checked.
- Local Markdown targets and diff/scope checks passed. This receipt was appended
  after the complete gate; no proof, fixture or registry changed afterward.
- No native executable suite, benchmark, hosted CI, exact FP rounding, automatic
  success or bit/native verification is claimed. Empty/unbounded/exceptional
  images and general three-valued logic remain deferred. Work remains local.

## Executable Word two-corner reference (2026-11-23)

Local branch `proof/word-two-corner-selector`, based on main
`32f5d1c8366e08e155110e99d969a16fa12fd4f2`, tree
`c0e6eefad8d727d5260372bc2220b32559f485f2`. This branch is independent of draft
#28 and does not contain the exact image-hull commit. See
[scope and pending native gates](WORD_TWO_CORNER.md).

- Pinned Lean 4.19.0 / existing pinned mathlib: focused `WordTwoCorner` build and
  fresh `tests/WordTwoCorner.lean` passed. Fixture audit: 42 theorem/axiom
  declarations. All six sign rows, every invalid endpoint position, reversed
  intervals, zero touching/crossing/both signs, oversized words and selected
  failure stages are covered. No-call statements quantify over arbitrary callbacks.
- Full local `./check.sh`: 29 tests in 329.422 seconds, no skips; 942 named audits,
  1,818 namespace declarations, 122 libraries and 55 fresh semantic fixtures.
  Audit-rejection controls and explicit pinned C API checkout comparison passed.
- Executable Lean smoke checks produced `([], none)` for mixed `[-2,3]/[1,+∞]`
  and the two expected requests with `[1/2,2]` for the valid `[1,2]/[1,2]` control.
  Kernel fixtures prove selected CallSound contracts and standalone enclosure;
  the omitted old observation fails, so old assembly is unavailable.
- Raw-word selection for the signed-zero and negative-minsubnormal controls is
  checked without normalization. Native quotient bits were not measured.
- Local Markdown file targets and diff/scope checks passed. This receipt was
  appended after the full gate; no proof, fixture or registry changed afterward.
- No C/core/flags/default path, native executable, caller fenv/status check,
  benchmark, renderer, native/Word bridge proof or FP assumption change. The
  optional native experiment and matched direct/sine/cosine measurements remain
  pending. This is the completed local proof/reference milestone, not native
  deployment qualification. No push or PR publication was performed.

## Binary64 key foundation checkpoint (2026-11-23)

Base: `b122f657caceafbfeaa2c0eeafc2dc01bdb769d6`, with public main ancestor
`32f5d1c8366e08e155110e99d969a16fa12fd4f2`. Isolated local branch
`proof/binary64-key-foundation`; no native or Chapter 2 changes.

- `lake build Binary64Key` and `lake env lean tests/Binary64Key.lean` passed;
  19 new named theorems and 16 kernel-checked fixture declarations.
- Full `./check.sh` passed: 29 tests in 316.026 seconds, no skips;
  961 named axiom audits and 1,863 namespace theorem/axiom declarations;
  123 libraries and 56 semantic fixtures. The pinned C API comparison used an
  explicitly supplied read-only checkout and passed.
- 641 local Markdown file links resolved and `git diff --check` passed.
- No `sorry`, custom axiom, `native_decide`, new FP assumption, native integration
  or benchmark was added. The original selector, prior experiment and Chapter 2
  worktrees remain unchanged.

This qualifies the finite guard, concrete UInt64/Nat key bridge, unsigned unit
ordering and reference regression controls only. Decoded rational order,
complete request equality and the faster native selector remain unproved and
unimplemented. Selector-only/end-to-end benchmark gates therefore remain pending.

## Complete key-selector continuation and native comparison (2026-11-23)

Continuation of retained checkpoint `5f898703d3d79b21133bee3dfbee48c9cdf9dfa1`,
on isolated local branch `proof/binary64-key-selector`.

- Decoder scaling, signed decoded order/equality and exact ordered raw request
  equivalence are proved. Explicit trace equality, rejection/no-call, standalone
  enclosure and the conditional one-way refinement are kernel-checked.
- Focused `KeyTwoCorner` build and all nine new selector fixture declarations passed.
- Full `./check.sh`: 29 tests in 319.580 seconds, no skips; 979 named audits,
  1,900 namespace declarations, 124 libraries, 57 fixtures; pinned C API comparison
  passed. No `sorry`, custom axiom or `native_decide` was introduced.
- Opt-in compiled native qualification: 1,544 direct cases, 184 invalid/no-call
  cases and 45 kernel comparisons passed, including raw request comparisons,
  decoded containment, signed-zero differences, mode/flag preservation and
  recorded NaN canonicalization. Existing full hardware suite and unchanged core
  instruction/oracle/fault gates passed.
- Matched measured end-to-end outputs: 270,000 successful; paired-call counts
  720,000 four-corner versus 360,000 for each selected route. Selector-only trials
  processed 20,000 inputs per route (15,000 valid, 5,000 rejected).
- Timings and raw evidence hashes are in
  [the experimental results](experiments/key_two_corner/RESULTS.md). Ranges overlap
  for several workloads; no production or cross-platform guarantee is claimed.
- No C arithmetic, shipping/default paths, FP assumptions or existing worktrees
  were changed. Actual signaling-NaN transport, native Float/Word correspondence
  and C execution remain outside the formal proof. No publication or merge.

## Chapter 2 finite strict comparison (2026-11-23)

Independent local milestone based on merged main
`868c65f6ce88f9e5074136658dbbf9cddab9f1b0`, without the exact-image-hull PR.
`StrictComparison` proves exact Boolean image equality for independent finite
ordered rational intervals interpreted over reals, the three iff endpoint
criteria, explicit mixed witnesses, the Boolean interval interpretation and
information refinement. Tupper §§2.7.2 and 2.9.2 were visually checked at printed
pp.24 and 27 / PDF pp.40 and 43. The fixture includes both touching directions,
equal singletons, independent versus shared-witness comparisons (both x<x and
x<x+1 controls), and malformed raw pairs outside the ordered constructor.

Focused `lake build StrictComparison` and
`lake env lean tests/StrictComparison.lean` passed without warnings; the fixture
namespace audits 33 declarations. The complete pinned `./check.sh` passed:
29 tests in 467.249 seconds, 989 named axiom audits, 1,927 namespace declarations,
125 registered libraries and 58 fresh semantic fixtures. This includes the
explicitly supplied pinned C API checkout comparison and negative audit and
registry controls. All 664 local Markdown file links resolve and diff checks
pass. Only the standard allowed axioms are accepted by the enforced policy;
there are no new axioms or floating-point assumptions.

No native executable suite, benchmark, C/FFI/default change or hosted CI run is
claimed. Boolean composition and exceptional endpoints remain deferred; mixed
attainability is specific to the explicitly independent comparison domain.
This receipt was appended after the full gate, with no proof/fixture/registry
changes afterward. The milestone remains local, with no branch push or PR.

## PR #28 reconciliation after #29 (2026-11-23)

Merged main `868c65f6ce88f9e5074136658dbbf9cddab9f1b0` into the existing
exact-image-hull branch at `f7619bad4fc142443833bb217a8f279002200e4d`, retaining
both parents without rewriting history. The five additive conflicts were
`Audit.lean`, `lakefile.toml`, `tests/test_project_integration.py`, `README.md`
and this validation log. Both registries and all historical receipts remain.
All 23 changed files outside those overlaps were checked byte-for-byte against
their respective reviewed source commits (five image-hull files and eighteen
main-side files). No proof, fixture, native arithmetic or default policy changed.

On the reconciled tree, the complete pinned `./check.sh` passed: 29 tests in
454.218 seconds, 993 named axiom audits and 1,915 namespace declarations;
125 libraries and 58 fresh semantic fixtures. The optional explicitly supplied
C checkout comparison against the pinned API inventory passed, along with the
negative audit/registry controls. All 666 local Markdown file links resolve;
`git diff --check` passes. No hosted CI or native executable rerun is claimed.
This receipt was appended after the gate; only documentation changed afterward.
The PR remains a draft and has not been merged.

## Chapter 2 finite Boolean composition (2026-11-23)

Local milestone on main `7220861b8ec1ac1c3a80d46b4dbc4bc96bf5ea92` after
merged #31. Reuses `StrictComparison.Truth` for exact independent not/and/or
images, joint-relation/common-witness subset soundness, comparison bridges and
finite table algebra. The correlated complement controls have exact mixed
marginals but singleton conjunction/disjunction images; the fixture also uses
real comparison outcomes, empty joint domains and conservative mixed bounds.
Source §2.9.2 was read in the existing local Markdown and visually checked on
printed p.27 / PDF p.43. Negation is documented as derived; §2.11.4 domain
conjunction remains deferred. The author's contents independently confirms the
checklist correction to §§2.15.1–8, with no added coverage claim.

Focused `lake build BooleanComposition` and
`lake env lean tests/BooleanComposition.lean` passed; the fixture audits 19
declarations. The full pinned `./check.sh` passed: 29 tests in 455.153 seconds,
1,021 named axiom audits, 1,978 namespace declarations, 127 libraries and 60
fresh semantic fixtures. The explicit pinned C API comparison and negative
audit/registry controls passed. All 687 local Markdown file links resolve and
diff checks pass. No warnings or errors occurred in the final full gate.

Only the validation receipt was appended after the gate; no proof, fixture or
registry changed afterward. No custom axioms, new FP assumptions, native/default
changes, benchmark, hosted CI, branch push or PR for this milestone. This is not
an exact correlated-formula interpreter or the source's full logic/domain API.

## Chapter 2 same-parameter domain constraints (2026-11-24)

Local follow-on based on Boolean composition commit
`db15a70d89e0a870c6b70f8bb1deb916d1bdc03d` (regular open PR #32), with main
still `7220861b8ec1ac1c3a80d46b4dbc4bc96bf5ea92`. The original prerequisite
worktree and public PR are unchanged. The source transcription and original PDF
printed pp.35–36 / PDF pp.51–52 were checked for §2.11.4.

The finite predicate-level bridge proves same-parameter constraint conjunction,
F/TF/T classification compatibility, classification-preserving weakening, and
composition into existing universal partial-enclosure semantics. An existing
reciprocal-sum domain theorem supplies a concrete expression instance. The
fixtures cover incompatible shared witnesses, shared closed boundaries, a hole,
an actual pole, partial guards, empty constraints, order/repetition invariance,
and the empty-input-fiber limitation. This is not the full numeric description
language or a domain-demotion generator. The completion ledger records the
remaining section-by-section source obligations without marking Chapter 2 done.

Focused `lake build DomainConstraints` and
`lake env lean tests/DomainConstraints.lean` passed; the new fixture's enforced
namespace audit covers 28 declarations. The complete pinned `./check.sh` passed:
29 tests in 287.851 seconds, 1,035 named axiom audits, 1,997 namespace
declarations, 128 libraries and 61 fresh semantic fixtures. The explicitly
supplied pinned C API comparison and negative audit/registry controls passed.
All 702 local Markdown file links resolve and `git diff --check` passes. The
final full gate reported no warnings or errors.

Only this receipt was appended after that gate. No proof, fixture or registry
changed afterward. No custom axioms, new FP assumptions, native/default changes,
benchmark or hosted CI run. No native executable rerun is claimed. This follow-on
remains local for review, with its dependency on #32 explicit; no merge occurred.

## Finite Hansen interval coefficients (§2.14)

The finite coefficient proof and fixture were focused-checked, then the complete
pinned `./check.sh` passed with `RELGRAPH_CHECKOUT` supplied: 30 tests in
488.032 seconds, 1,544 named axiom audits, 2,859 namespace declarations,
170 libraries and 103 fresh semantic fixtures. The pinned C API comparison,
negative audit/registry controls, 1,041 local Markdown links and `git diff
--check` passed. The new fixture's namespace audit covers 30 declarations.

The proof uses only the existing axiom allowlist (`propext`, `Classical.choice`,
`Quot.sound`); no project axiom, placeholder or FP premise was added. No native
backend, default or hardware contract changed, and no native executable rerun
or hosted CI run is claimed. After the gate, only documentation and this receipt
were finalized; proofs, fixtures and registries remained unchanged. The original
executor briefly disconnected before registration, then recovered; no failed
or partial gate is counted as qualification. A local Git bundle preserves the
checkpoint and final candidate.

## Hansen sets of finite real coefficients

The focused `HansenRealSets` build and kernel fixture passed; the fixture audit
covers 23 declarations. The complete pinned `./check.sh` with the explicit
pinned C checkout passed: 30 tests in 487.763 seconds, 1,556 named axiom audits,
2,871 namespace declarations, 171 libraries and 104 fresh semantic fixtures.
The disconnected-image control was finalized before the full gate reached its
fixture phase. The pinned C API comparison, negative audit/registry controls,
1,051 local Markdown links and `git diff --check` passed. No warnings or errors
were reported by the completed gate. Candidate code/fixtures/registries were
committed at d56ca66b4b3c31ce81b7ab372f5a27f02dfee7da; only this receipt was
added afterward.

No project axioms, placeholders, expanded FP contract or native/default changes.
The proofs use only the existing `propext`, `Classical.choice`, `Quot.sound`
allowlist. Convexity is an explicit mathematical premise of the exact interior
and boundary characterization, not a new floating-point assumption. No native
executable rerun, hardware execution, benchmark or hosted CI is claimed. A local
verified recovery bundle preserves the candidate.

## Uniform source-format separation and general-radix normalization

Focused `FormatNormalization` build and fixture passed, including 24 audited
fixture declarations. The full pinned `./check.sh` with the explicitly supplied
pinned C checkout passed: 30 tests in 493.306 seconds, 1,565 named axiom audits,
2,890 namespace declarations, 172 libraries and 105 fresh semantic fixtures.
Pinned API comparison and negative audit/registry controls passed. All 1,061
local Markdown links resolve and `git diff --check` passes. The completed gate
reported no warnings or errors.

The exact proof and fixtures are in checkpoint
1cfcd9e490679fe9f4b3bc12366909d0a8762525. Only documentation wording and this
receipt were finalized afterward; proof, fixture and registry content did not
change. The local recovery bundle preserves the final candidate. The source
images on printed pp.18–19 / PDF pp.34–35 were inspected directly; external
feedback was used as a lead, not as evidence replacing the source or kernel.

No new project axioms, placeholders or FP premises. The existing allowlist
(`propext`, `Classical.choice`, `Quot.sound`) remains unchanged. No native/default
changes, hardware execution, executable normalizer, benchmark or hosted CI claim.

## Exceptional right-infinity addition family transfer

Focused `InfiniteAdditionTransfer` build and fixture passed; the fixture audit
covers 15 declarations. The complete pinned `./check.sh` with the explicit
pinned C checkout passed: 30 tests in 513.258 seconds, 1,574 named axiom audits,
2,899 namespace declarations, 173 libraries and 106 fresh semantic fixtures.
Pinned API comparison and negative audit/registry controls passed. All 1,069
local Markdown links resolve and `git diff --check` passes; the completed gate
reported no warnings or errors.

The proof, fixtures and registries are in checkpoint
e2039583744063fe26014d9e336b0f22147455ed and did not change during qualification.
Only source-scope wording and this receipt were finalized afterward. A verified
local recovery bundle preserves the final candidate. No new project axioms,
placeholders or floating-point premises; the existing axiom allowlist remains
unchanged. No exceptional observation row, native arithmetic or default path
changed. No native executable run, benchmark or hosted CI is claimed.

## Partial square-root hull transfer

Focused `RootTransfer` build and kernel fixture passed; the fixture audit covers
21 declarations. The complete pinned `./check.sh` with the explicit pinned C
checkout passed: 30 tests in 522.265 seconds, 1,588 named axiom audits,
2,913 namespace declarations, 174 libraries and 107 fresh semantic fixtures.
Pinned API comparison and negative audit/registry controls passed. All 1,077
local Markdown links resolve and `git diff --check` passes. No warnings or
errors were reported by the completed gate.

Proof, fixtures and registries are unchanged from checkpoint
c5034f5d0393471cc7af99aae0efda8f6ff71fa7; only this receipt was appended after
the gate. A verified local recovery bundle preserves the candidate. No new
project axioms, placeholders, FP assumptions or exceptional observation rows.
The existing axiom allowlist remains unchanged. No native/default changes,
hardware execution, benchmark or hosted CI is claimed. Exactness uses the
proved no-new-nonnegative-input criterion; unconditional commutation is refuted
by the checked open-negative-boundary example.

## Exact partial-image transfer and finite-gap certification

Qualified proof checkpoint `6312041ea5018511d2d7df1e80f3b013d547fd02`, based on
merged #50 (`063524a39110d154054c06b3697ee8eee747514f`), with pinned Lean 4.19.0
and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- Full `./check.sh`: build passed; 1,602 named axiom audits and 2,929 namespace
  declarations passed; 30 Python tests passed in 496.466 seconds, including
  108 fresh semantic fixtures and the explicit pinned C API comparison.
- All 15 new fixture declarations passed the kernel audit. The finite rational
  gap checks use kernel reduction; no `native_decide`, new axiom or placeholder.
- 175 library registrations; 1,086 local Markdown links checked, none broken;
  `git diff --check` passed. Full log contains no warnings/errors.
- Initial gate exposed an example-library dependency in the new fixture. It was
  stopped, the reciprocal specialization changed to core `divRel 1`, and the
  dependency test plus the complete gate above rerun successfully.
- A cloud reconnect interrupted the tool session handle, not the final gate
  process; its surviving log records every test passing and the final `OK`.
- No FP contract, hardware/default path or native integration changed; no new
  native benchmark or hardware qualification is claimed.

This receipt was appended after the successful gate; proofs, fixtures and
registration files are unchanged from that checked checkpoint. See
[scope and limitations](PARTIAL_IMAGE_TRANSFER.md), especially the distinction
between exact image transfer and universal definedness.

## Constructive finite value/domain conversion

Qualified proof checkpoint `cfb56e0c4e217bcf7bc129251c19252ad41954a5` against
merged #51 (`e04842e628873e6e90ecf89bea3d64cd9bf41cbd`), using Lean 4.19.0
and pinned mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- Full `./check.sh` passed: build, 1,619 named axiom audits, 2,973 namespace
  declarations, and 30 Python tests in 493.440 seconds. No warnings or errors.
- 109 semantic fixtures ran in fresh Lean processes, including 25 new
  kernel-audited fixture declarations. A nine-case `#eval` control executed the
  same pure rational reference checks; it is not hardware interval execution.
- Module/dependency regression passed independently before the full gate;
  176 libraries registered. Explicit pinned C API comparison passed.
- 1,106 local Markdown links passed before this receipt; `git diff --check`
  passed. No new axioms, unproved placeholders, FP premises or native/default
  changes. Existing proof axiom allowlisting remains enforced.

Only this receipt is appended after qualification; proofs, fixtures and registry
entries are unchanged. [Scope](PIECE_DOMAIN_CONVERSION.md) distinguishes exact
per-choice domain classification from conservative numerical closure. The
closeout matrix records the remaining constructive-composition and source gaps.

## Guarded composition of generated piece domains

Qualified proof checkpoint `cc35eb41dc1571a0853d7cacce8a96b048031510`, based on
merged #52 (`3ebd93c661d74bb33c5aacc2fd65efe0cd668f2a`), using Lean 4.19.0
and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- Full `./check.sh` passed: build, 1,629 named axiom audits, 3,001 namespace
  declarations, and 30 Python tests in 511.076 seconds; no warnings/errors.
- 110 fresh semantic fixtures, including 35 new kernel-audited declarations.
  Six pure reference cases also executed through `#eval`; no hardware execution
  or native performance qualification is claimed.
- 177 libraries registered; the dependency regression passed before the full
  gate, and the explicit pinned C API comparison passed in the full gate.
- 1,123 local Markdown links checked before this receipt, no broken links;
  `git diff --check` passed. No new axiom, placeholder, FP premise, native or
  default-path change.

Only this receipt was appended after qualification. Proofs, fixtures and
registries remain unchanged from the checkpoint. See
[scope and failure controls](GUARDED_PIECE_COMPOSITION.md): success preserves
same-choice classification; whole-hull guard failure remains unknown, and
independent coordinate witnesses cannot justify an existence claim.

## Affine reciprocal domain splitting — 2026-11-25

Qualified proof checkpoint `2b68b595eae52140ef27822a251f375489a38ce9`
against merged #53, `518a2922d92bf313a0df18351bd2209a2bc81f2f`.
During qualification, documentation-only checkpoint
`a87d391` clarified the visually checked SIGGRAPH source wording; no proof,
fixture, registry or build input changed. The final commit adds this receipt.

- Full pinned `./check.sh`: build and audit passed; **30 tests in 521.534s, OK**.
- **1,639** named axiom audits; **3,022** namespace declarations; **111**
  fresh registered semantic fixtures; **178** libraries.
- New fixture: **32** audited declarations and the executable rational control
  `[true,true,false,true,true,false]` at `[0,1/4,1/2,3/4,1,2]`.
- Pinned C API comparison used the explicit existing relgraph checkout and passed.
- Local link check before this receipt: **1,133**, none broken; final link and
  `git diff --check` rerun after adding the receipt.
- No new project axioms, placeholders, native-decide proofs, FP premises,
  native/backend files or default path changes. The established axiom allowlist
  remains `propext`, `Classical.choice`, `Quot.sound`.
- No hosted CI dispatched or native split implementation run. This is a
  mathematical/reference descriptor construction with exact rational tests.

See [scope and source correspondence](AFFINE_POLE_SPLIT.md) and the updated
[closeout matrix](CHAPTER2_CLOSEOUT.md). The recovery bundle and complete local
log are retained outside the repository; neither contains a public runtime change.

## Guarded unbounded-piece composition — 2026-11-25

Full qualification ran on proof checkpoint
`4c8d53f8f0e001ec0a247508df6904f4227c6807`, tree
`67ccd5104100a73000fe7d6195f97867094c78e0`, based on merged #54
`ec6962410ce6a7a178e10a061add99691c30fa29`. Only this receipt is added afterward;
proofs, fixtures, registries and other documentation are unchanged.

- Pinned full `./check.sh`: build and audit passed; **30 tests in 532.786s, OK**.
- **1,653** named axiom audits, **3,047** namespace declarations,
  **112** fresh semantic fixtures, **179** libraries.
- New fixture: **37** audited declarations; compiled rational controls return
  `[true,true,true,false,false,false]`. Source reciprocal rays, pole/empty/open
  boundaries, the convex-hull gap, non-attainment and absence of exceptional
  members are kernel checked.
- Focused registry/dependency check: one test passed in 121.262s.
- Explicit pinned C API comparison passed using the existing checkout. No
  native code or executable hardware path changed or ran for this milestone.
- Local links before this receipt: **1,149**, no broken links; links and
  `git diff --check` rerun on the final documentation tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP assumptions or default-path changes. Existing allowlist unchanged:
  `propext`, `Classical.choice`, `Quot.sound`. No hosted CI dispatched.

The [scope note](UNBOUNDED_PIECE_COMPOSITION.md) separates exact representation
translation, sound reciprocal enclosure and exact domain preservation. The
[closeout matrix](CHAPTER2_CLOSEOUT.md) records the recommended substantial
remaining packages without claiming chapter completion. A verified local Git
bundle and complete log are retained outside the repository.

## Scalar numeric foundations — 2026-11-25

Proof checkpoint `ed7c8c01a774a536005b91c40027a75dc6e45ecb`, based on merged
#55 main `400606808c2d8ba893bf921fed62baeac490e67f`, passed the complete local
`./check.sh` with the pinned Lean 4.19.0/mathlib environment and explicit
`RELGRAPH_CHECKOUT` inventory comparison. Only source-review detail and this
receipt were added afterward; proof, fixture and registry bytes are unchanged.

- Build and direct audit passed: **1,676 named axiom audits**, **3,072 namespace
  declarations**, **180 libraries**, **113 fresh semantic fixtures**.
- **30 tests passed in 536.398s**, including pinned API comparison, axiom-policy
  rejection controls, module registration and semantic-fixture integration.
- New focused fixture passed: **13 audited declarations**; **23** new named
  library theorem audits. Guarded zero/nonzero division, rational perfect-square
  and irrational controls, real/complex root-domain change, zero and nonreal
  roots, and representation existence are checked.
- Local file links: **1,159**, no broken links before this receipt; link and
  `git diff --check` checks rerun on the final documentation tree.
- Existing allowlist unchanged: `propext`, `Classical.choice`, `Quot.sound`.
  No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  floating-point premises, native/default changes, or hosted CI dispatches.
- No native executable qualification was required or claimed: this is a
  proof-only correspondence using the actual existing partial-real relation.

A verified recovery Git bundle and full local log are retained outside the
repository. The [source scope](NUMERIC_FOUNDATIONS.md) and
[closeout matrix](CHAPTER2_CLOSEOUT.md) retain the remaining rounded-algebra,
exceptional-semantics and broader Chapter 2 obligations explicitly.

## Finite directed-operation algebra — 2026-11-25

Proof checkpoint `13b9bf671eb080af65cc5a30bc814fbb649bdb9a` on merged #56 main
`b2d8318c0b2cf0d0e86b85ac40beb9e73c0efb46` passed the complete local
`./check.sh` with pinned Lean 4.19.0/mathlib and explicit `RELGRAPH_CHECKOUT`
comparison. This receipt is the only subsequent change; the qualified proof,
fixture, registry and source-scope bytes are unchanged.

- Build and direct audit passed: **1,691 named audits**, **3,087 namespace
  declarations**, **181 libraries**, **114 fresh semantic fixtures**.
- **30 tests passed in 519.690s**, including pinned C API comparison, audit
  rejection controls, module registration and semantic-fixture integration.
- Focused new fixture: **13 audited declarations**. **15** new named library
  theorems cover finite success/extremality, leastness, uniqueness, actual
  partial-operation domains, functionality-qualified soundness, commutativity
  and represented identities/cancellation.
- The fixtures distinguish a zero denominator from an out-of-range quotient,
  check directed nonassociativity without overflow, reject loose nonoptimal
  endpoints and empty families, and separate enclosure from attainment.
- **1,168 local links**, none broken before this receipt; local links and
  `git diff --check` rerun on the final tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP assumptions, native/C/default changes or hosted CI dispatch. Audit
  allowlist unchanged: `propext`, `Classical.choice`, `Quot.sound`.
- This is a proof-only partial mathematical operation graph. No executable
  native integration, runtime performance or exceptional IEEE behavior claimed.

The [source scope and discrete residuals](DIRECTED_OPERATION_ALGEBRA.md) retain
printed decimal/multiplication examples, nearest rounding and mixed distributive
laws as distinct tasks. A verified recovery bundle and full gate log are
retained outside the repository.

## Source-rounded algebra — 2026-11-25

Proof checkpoint `529575617a61b16749ccd1e2f0b7ba9965ceeaf9`, based on merged
#57 main `c71df0ef066b4529adeb3bc2a1bb16128dc83da4`, passed the complete local
`./check.sh` with pinned Lean 4.19.0/mathlib and explicit `RELGRAPH_CHECKOUT`
comparison. This receipt is the only subsequent change; all proof, fixture,
registry and source-scope bytes are unchanged.

- **30 tests passed in 538.647s**, including pinned C API comparison,
  audit-rejection controls, registration and fresh semantic fixtures.
- **1,732 named audits**, **3,217 namespace declarations**, **182 libraries**,
  **115 semantic fixtures**. The new library has **41** named theorem audits;
  its focused fixture audit passed for **23** declarations, without warnings.
- Kernel controls cover the literal/repaired decimal discrepancy, downward
  reassociation's zero result versus printed 10000, all three multiplication
  modes and all five independently quantified distributive mode sites,
  represented inputs, an unresolved nearest tie, conservative exceptional
  observation extension, and numerical versus structural infinity equality.
- **1,177 local links**, none broken before this receipt; links and
  `git diff --check` rerun on the final tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP premises, native/C/default changes or hosted CI dispatch. Existing axiom
  allowlist unchanged: `propext`, `Classical.choice`, `Quot.sound`.
- The local rational observation table is certified only at the theorem's
  required sites; it is not a general rounder or a native arithmetic experiment.

The [source report](SOURCE_ROUNDED_ALGEBRA.md) distinguishes the original
coefficient model, separately labeled digit repair, reproduced calculations,
checked discrepancies and remaining conventions. Verified recovery bundle and
full gate log are retained outside the repository.

## Global nearest minimizers — 2026-11-25

Proof checkpoint `986657249882a1b65d6bf395ee2ceb67a2c3a85b`, based on merged
#58 main `207146bf296dc896831e050903a6446ed780b6d8`, passed the complete local
`./check.sh` with pinned Lean 4.19.0/mathlib and explicit `RELGRAPH_CHECKOUT`.
The final changes after that checkpoint are this receipt and a closeout wording
correction distinguishing proved tie characterization from unselected tie policy;
proof, fixture and registry bytes are unchanged.

- **30 tests passed in 540.962s**, including the pinned C API comparison,
  audit-rejection controls, registration and fresh semantic fixtures.
- **1,749 named audits**, **3,241 namespace declarations**, **183 libraries**,
  **116 semantic fixtures**. All **17** new named theorems are audited; the
  focused fixture audit passed for **13** declarations without warnings.
- Controls cover irrational inputs, empty/singleton families, adjacent midpoint
  ties, equal-distance non-minimizers, out-of-range mathematical minimization,
  rational correspondence, both decimal inverse failures and positive controls.
- **1,188 local links**, none broken before this receipt; links and
  `git diff --check` rerun on the final documentation tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP premises, native/C/default changes or hosted CI dispatch. The allowlist
  remains `propext`, `Classical.choice`, `Quot.sound`.

The [source scope](NEAREST_MINIMIZERS.md) distinguishes mathematical finite
minimization from tie selection and overflow, and literal from repaired decimal
families. The printed format parameter conventions were visually rechecked.
A verified recovery bundle and full gate log are retained outside the repository.

## Rational-expression family closure — 2026-11-25

Proof checkpoint `ebeea793ab2d614a5e97909c63bff53f26154438`, based on merged
#59 main `3f43c9a39a648ff482d2f65c8772835c7fe1422b`, passed the complete local
`./check.sh` with pinned Lean 4.19.0/mathlib and explicit `RELGRAPH_CHECKOUT`.
This receipt is the only subsequent change; proof, fixture, registry and
source-scope bytes are unchanged.

- **30 tests passed in 563.562s**, including pinned C API comparison,
  audit-rejection controls, registration and fresh semantic fixtures.
- **1,759 named audits**, **3,288 namespace declarations**, **184 libraries**,
  **117 semantic fixtures**. All **10** new named theorems are audited; the
  focused fixture audit passed for **25** declarations. No warnings or errors
  were reported by the full gate.
- Controls cover inherited cancellation holes, zero times an undefined child,
  nonlinear divisor guards, shared versus independent coefficient choices,
  open finite-piece boundaries, empty and mixed domain classifications, and
  failure of exact square representation by a single affine function.
- **1,196 local links**, none broken before this receipt; local links and
  `git diff --check` rerun on the final tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP premises, native/C/default changes or hosted CI dispatch. The audit
  allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

The [source scope](RATIONAL_FAMILY_CLOSURE.md) records the visually checked
§2.11.4 constraint rule, exact same-witness graph/classification correspondence,
and limits of the mathematical polynomial representation. The translator uses
noncomputable mathlib polynomial operations; no executable solver or native
integration is claimed. A verified recovery bundle and full gate log are
retained outside the repository.

## Guarded fractional-linear output projection — 2026-11-25

Proof checkpoint `00ae8ec86d6b92a78ee61f0fcb73b0c41cd7effd`, based on merged
#60 main `e30ee011daff740034fd02d9ca3326700410a261`, passed the complete local
`./check.sh` with pinned Lean 4.19.0/mathlib and explicit `RELGRAPH_CHECKOUT`.
This receipt is the only subsequent change; all proof, fixture, registry and
source-scope bytes are unchanged.

- **30 tests passed in 573.629s**, including pinned C API comparison,
  audit-rejection controls, registration and fresh semantic fixtures.
- **1,773 named audits**, **3,314 namespace declarations**, **185 libraries**,
  **118 semantic fixtures**. All **14** new named theorems are audited; the
  focused fixture audit passed for **43** declarations. No warnings or errors
  were reported by the full gate.
- Kernel controls cover exact reciprocal rays versus the hull, open input
  boundaries, canceled and parameter-only holes, missing asymptotic values,
  empty inputs and the necessity of the nonzero determinant certificate.
- The actual reference `#eval` query vectors returned `[false, true, false,
  true]` and `[true, false, false, true]`, matching separately kernel-proved
  decisions. These are rational reference executions, not native FP tests or
  timings; the old singleton evaluator and default paths are unchanged.
- **1,205 local links**, none broken before this receipt; local links and
  `git diff --check` rerun on the final tree.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP premises, native/C/default changes, dependency changes or hosted CI
  dispatch. The allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

The [source scope](FRACTIONAL_PROJECTION.md) distinguishes exact real witness
elimination, the effective certified rational query, and closed-hull
approximation. General projection, output interval enumeration and source
exceptional semantics are not inferred. A verified recovery bundle and full
gate log are retained outside the repository.

## Finite monotone union projection (2026-11-25)

Qualified proof checkpoint `3ae7be89c52bfb596077cf57579919b6f2d594c4`, based on
merged #61 (`c6664a7e848b2548f80793bfacf7fd447f243ab8`). This receipt is the only
subsequent tracked change; the proof, fixtures, registries and source-scope notes
are unchanged from the full gate.

- Full `./check.sh` passed: library build, direct audit, and **30 tests in
  554.810 seconds**, including the explicitly supplied pinned C checkout
  comparison and all **119** fresh-process semantic fixtures.
- **1,791 named axiom audits**, **3,346 namespace declarations**, **186 libraries**;
  no warnings or errors. The focused new fixture audited **24** declarations.
- Kernel controls cover square's noninjectivity, decreasing open/closed flags,
  disjoint union exclusion, empty and singleton inputs, retained parameter
  guards, missing strictness/continuity and a pole endpoint counterexample.
- The actual rational reference query returned `[true, false, false, true]`,
  matching separate kernel-checked assertions.
- **1,213 local file links** passed before this receipt; final links and
  `git diff --check` were rerun. The recovery bundle was independently verified.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP assumptions, dependency pins, native/C/default edits or hosted CI dispatch.
  The allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

[Source scope and exact premises](MONOTONE_UNIONS.md) distinguish finite monotone
branch projection, effective square-piece construction and pole-aware inverse
descriptions from general branch discovery or arbitrary closure algorithms.

## Canonical ordinary digit correspondence (2026-11-25)

Qualified proof checkpoint `0e527c46c7b14d966432f073da9060aa71a37891`, based on
merged #62 (`0d0fa61ee3d256e9873bae4be3355d9940158a20`). Only this validation
receipt was added afterward; proofs, fixtures, registries and source-ledger
contents are unchanged from the full gate.

- Full `./check.sh` passed: build, direct audit, and **30 tests in 614.690
  seconds**, including all **120** fresh-process semantic fixtures and the
  explicitly supplied pinned C API checkout comparison.
- **1,812 named axiom audits**, **3,377 namespace declarations**, **187 libraries**.
  No warnings or errors. The focused new fixture audited **16** declarations.
- Kernel controls check terminating and repeating decimal behavior, rational
  prefixes, negative integer parts, zero/one, invalid alphabets, canonical
  uniqueness and non-normalized place ambiguity. No arbitrary-real digit
  oracle or new native execution is claimed.
- **1,242 local file links**, none broken before this receipt; final links and
  `git diff --check` rerun. Recovery bundle verification passed.
- No new project axioms, placeholders, unsafe/native-decide proof shortcuts,
  FP premises, native/C/default changes, dependency changes or hosted CI.
  The existing allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

[The proof scope](DIGIT_EXTRACTION.md) distinguishes mathematical floor-based
extraction and arbitrary canonical-stream reconstruction from executable online
algorithms. The eight-subsection ledger keeps the infinite continued-fraction
converse and other remaining source obligations explicit.

## Arbitrary infinite simple continued fractions (2026-11-25)

Qualified proof checkpoint `57749e2de9e5b855256192d6028ee072589f8ebe`, based on
merged #63 (`06ca77feb08420112beab5d1bc9d2a828c27a629`). This receipt is the only
subsequent tracked change; proofs, fixtures, registries and source notes remain
identical to the full-gate revision.

- Full `./check.sh` passed: build, direct audit, and **30 tests in 583.129
  seconds**, all **121** fresh-process fixtures, and the explicit pinned C API
  checkout comparison.
- **1,839 named axiom audits**, **3,413 namespace declarations**, **188 libraries**;
  no warnings or errors. The new focused fixture audited **14** declarations.
- Kernel controls cover all-one infinite tails, unbounded positive coefficients,
  exact reconstruction/uniqueness, finite-evaluation correspondence, a concrete
  error bound and failure of dropping admissibility. The actual rational prefix
  evaluation returned `[0, 1, 1/2, 2/3, 3/5]` as independently proved.
- **1,253 local file links** passed before this receipt; final links and
  `git diff --check` rerun. The local recovery bundle verified successfully.
- No new project axioms, placeholders, unsafe/native-decide shortcuts, FP
  premises, native/C/default changes, dependency changes or hosted CI dispatch.
  The allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

[Source scope and proof chain](INFINITE_SIMPLE_CF.md) record that suffix-limit
existence is proved from admissibility before canonical recovery. Simple
fractions (§2.15.4), redundant fractions (§2.15.7) and GIA representations
(§2.15.8) are distinct; no signed/generalized converse or real-input oracle is
inferred from this theorem.

## Redundant signed continued fractions (§2.15.7)

Qualified proof checkpoint `4d93f6745d2d87d403476651717ba5d03cba2017`
against main `362761b6d852b17cde788a3d7a7d61fc1d7dd2ec`.
The subsequent commit adds only this receipt; proof, fixtures and registries
are unchanged from the full-gate candidate.

- Full `./check.sh`: passed, 30 tests in 574.437 seconds.
- 1,855 named axiom audits; 3,435 namespace declarations; 189 libraries;
  all 122 fresh-process semantic fixtures passed.
- Focused signed-fraction fixture: 19 audited declarations and executable
  prefix `0, -1/3, -3/8, -8/21`, matching the kernel proofs.
- Explicit pinned C API checkout comparison passed; no native integration or
  hardware changes were made or claimed.
- All 1,261 tracked Markdown local links resolved before this link-free receipt;
  final `git diff --check` passed. No warnings/errors in the full gate.
- No new project axioms, placeholders, unsafe proof shortcuts, floating-point
  premises, dependency changes or assumption-allowlist changes.
- Original PDF image checked at printed p.43 / PDF p.59. Infinite signed
  convergence, finite syntax limitations and the qualitative §2.15.8 discussion
  are distinguished in `REDUNDANT_CF.md` and the section/closeout ledgers.
- A verified local Git bundle preserves the committed checkpoint and ancestry.

## Finite-query canonical first-digit obstruction (§2.15.5)

Qualified proof checkpoint `0a1e793c16c559cfebe5d173f8e78a71bc7ec47e`
against main `32e0a188f4f3b4419952bff5c7129494501234d2`.
The subsequent commit adds only this receipt; proofs, fixtures and registries
remain identical to the full-gate candidate.

- Full `./check.sh` passed: 30 tests in 609.329 seconds.
- 1,878 named axiom audits; 3,471 namespace declarations; 190 libraries;
  all 123 fresh-process semantic fixtures passed.
- Focused fixture: 17 audited declarations. Executed trace `[4,0,4]`,
  paired outputs `(some 1,some 1)`, and exact alternate singleton `507/5120`,
  with matching kernel proofs and a different canonical digit.
- Explicit pinned C API comparison passed. No native integration or runtime
  changes were made or claimed.
- All 1,271 tracked Markdown local links resolved before this link-free receipt;
  final diff checks passed. No warnings/errors appeared in the gate log.
- No new project axioms, proof placeholders, unsafe shortcuts, FP premises,
  dependency or assumption-allowlist changes.
- Original PDF images checked at printed pp.42–43 / PDF pp.58–59. The precise
  deterministic interval-oracle model and exclusions for enriched/tagged names
  and redundant targets are documented in `FINITE_QUERY.md` and the ledgers.
- A verified local Git bundle preserves the checkpoint and ancestry.

## Signed continued-fraction coverage and extraction (§2.15.7)

Qualified proof checkpoint `f9e1ec4f86dd11049362e4101a6605c392fa5617`
against main `f9229192cf4d9bae8bef5153a7e0e5f4a7ee7188`.
The subsequent commit adds only this receipt; proofs, fixtures and registries
remain identical to the full-gate candidate.

- Full `./check.sh` passed: 30 tests in 619.028 seconds.
- 1,910 named axiom audits; 3,544 namespace declarations; 191 libraries;
  all 124 fresh-process semantic fixtures passed.
- Focused fixture: 14 audited declarations. Executed positive/negative rational
  expansions, integer termination and denominator descent matched kernel proofs.
- An initial full-gate attempt rejected a compiler-generated opaque specialization.
  Existing `nospecialize` practice fixed the executable generic definitions;
  the audit policy was not weakened, and the full gate above was rerun cleanly.
- Explicit pinned C API comparison passed. No native integration or hardware
  change was made or claimed.
- All 1,283 tracked Markdown local links resolved before this link-free receipt;
  final diff checks passed. No warnings/errors appeared in the successful log.
- No new project axioms, proof placeholders, unsafe shortcuts, FP premises,
  dependencies or assumption-allowlist changes.
- Original PDF image rechecked at printed p.43 / PDF p.59. The labeled lower-tie
  construction closes all-real coverage and rational extraction, not uniqueness
  of redundant syntax or the unspecified interval Euclidean algorithm.
- A verified local Git bundle preserves the committed checkpoint and ancestry.

## Mixed-precision dot product

`./hardware/check_mixed.sh` qualifies the compiled Lean entry point separately from
the existing binary64 gate. See [scope and oracle](MIXED_DOT_PRODUCT.md).
The kernel fixture is [MixedDotProduct](tests/MixedDotProduct.lean); its conditional
proof and the shared heterogeneous traversal are covered by the standard gate.
Native binary32 conformance remains an explicit, unproved adapter obligation.
