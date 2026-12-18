# Verification

> **Draft of 18 December 2026, for review.** The files in `projects/` now include the changes of 18 December
> (file names and machine-made names; see the README, "How this edition was made", step 5). They have not yet
> been built and checked. Everything below is the record of 17 December, for the tree before those changes: the
> trees in the table are not the trees now in `projects/`, and some paths below have since changed. This page
> will be replaced when the verification has been repeated.

Every project of this repository was built from scratch and every proof in it checked by several independent proof
checkers, on 17 December 2026. All 448 checks of the 59 target theorems, and all 50 whole-closure replays, pass.
The 60 standalone statements of [further theorems](#the-further-theorems) passed the same eight checks (480 checks).
The full record, with every log and the exports, is at <https://math.mit.edu/~drew/alpoge-anon-claude/>.

## What was checked

**Inputs.** Each project was built from this repository's own files: an archive of its directory, whose git tree
is in the table below. Each run recorded the SHA-256 of every file of the project before the build and again after
it. For every project the tree built is the tree in this repository (`git rev-parse HEAD:projects/<directory>`)
and every recorded hash is that of the repository's file. Lean v4.34.1 and Mathlib d13f23b
(`lake exe cache get`), nothing else; the build ran offline in a sandbox.

| Project | Git tree built |
| --- | --- |
| `01-torsion-lang-silverman-shafarevich` | `3c0701be6f2e2db4b9a9663f8dfb5fb47e298727` |
| `02-sharp-mordell-faltings-bmy` | `dd7133b8fd7f31eac8ccae57c5852ab8c2e04502` |
| `03-effective-mordell-skolem-ridout` | `fe941dea45f6e23e5d5f2d652738e9102ce12f27` |
| `04-bombieri-lang-heights-hypersurfaces` | `46a4799361d4b2097aacebe17975c12046c7972d` |
| `05-szpiro-fueter-polya-faltings-cosets` | `22697cc9f595ce4dc8b11fdfcc7cb3fdaa4109c0` |
| `06-vojta` | `b86b0f8d54b993cf1da8bfe524017f2c44e1a9d6` |
| `07-polynomial-values` | `5df42005433036c153a2915dbce1dc0dbbe7012b` |
| `08-uniform-mordell-count` | `6ca59f7acb3de4a8e34b940cc39785bcf0eb8e33` |
| `09-bombieri-lang-heights-explicit` | `1e53b016e53d1bdf7d2366fa0ed3af9422e5ec19` |
| `10-szpiro-over-rationals` | `241371e790e4930d64872bc3787f21b5c4b4708b` |
| `11-abc-roth-subspace-class-groups` | `281ebf8945164c86a1b5f2cbd1e4538b57037026` |
| `12-four-term-equation` | `970a82eef75deb3b5237ece4c58a4994e89dc0aa` |
| `13-abc-number-fields` | `93cdbf57140aefb1cb023057419b885026be79e3` |
| `14-l-function-zeros` | `7acd094f2caa7ec6de4ee442ab4883906604b467` |
| `15-zilber-pink` | `a5fafe9eca32f7344889d9be5506c09e5592d0bc` |

**Targets.** For each proof file `Statements/XProved*.lean`, a *challenge* file was made of the statement file `X`
published on 7 December 2026 ([`statements/X.lean`](statements/)), unchanged except that its placeholder
`theorem statement : Statement := sorry` is removed, followed by the theorem(s) the proof file proves, stated with the proof's own
names and left unproved: 59 target theorems in 56 proof files, proving the 41 published statements (some in parts).

**Checks, for every target** (on exports of the challenge and of the solution):

| Check | |
| --- | --- |
| con-leche `--compare` | the solution proves exactly the challenge's statements, from the standard axioms only |
| con-ron `--compare` | likewise, by an independent checker |
| con-leche, con-ron | type-check the whole solution export |
| nanoda | type-checks the whole solution export (bundled with Lean v4.36.0) |
| Lean default kernel | `leanchecker --from-export` (Lean v4.36.0) on the solution export |
| Lean paranoid kernel | `leanchecker-paranoid` on the solution export |
| judge | `lake comparator` (Lean v4.36.0), with Lean paranoid, nanoda, con-leche and con-ron as external kernels |

**Whole-closure replays, for every project:** the environment of the proof files (with everything they import,
Mathlib included) replayed from the compiled files by Lean v4.34.1's kernel (`leanchecker --fresh`) and by
lean4lean (built with Lean v4.34.1); one replay per proof file where the proof files of a project cannot be
imported together (the release declares some names in two modules that no proof imports together).

The runs used two 192-core machines (AMD EPYC 9R14), with up to six projects on a machine at a time, and an
unlimited process stack for every checker. The exports, logs and per-file hashes of every run are kept separately; every export
was checked, after copying, against the hash recorded when it was written.

**The further theorems** are treated in [their own section](#the-further-theorems).

## Results

✓: exit 0 (accepted). Build: wall-clock time of the full build on 192 cores, and the number of error lines.

| Project | Build | Proof file | con-leche | con-leche-compare | con-ron | con-ron-compare | nanoda | lean-default | lean-paranoid | judge | Replays |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 01-torsion-lang-silverman-shafarevich | 68 min, 0 errors | BombieriLangConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | LangSilvermanConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ShafarevichVarietiesProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ShafarevichVarietiesProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SzpiroConjectureSharpProvedF | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | TorsionConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 02-sharp-mordell-faltings-bmy | 54 min, 0 errors | AbcInequalityRelativeProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BogomolovMiyaokaYauProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveFaltingsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveShafarevichProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SharpMordellConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 03-effective-mordell-skolem-ridout | 45 min, 0 errors | EffectiveMordellProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | EffectiveMordellSharpProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveRidoutProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ErdosSzemerediProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | FueterPolyaExplicitProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | HeightConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SkolemPositivityProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SkolemProblemProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformMordellCountSharpProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 04-bombieri-lang-heights-hypersurfaces | 43 min, 0 errors | BombieriLangHeightsProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BombieriLangHypersurfaceProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SerreUniformityQuestionProvedWB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformBombieriLangProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 05-szpiro-fueter-polya-faltings-cosets | 43 min, 0 errors | BombieriLangConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BombieriLangHeightsProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveFaltingsCosetsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | FueterPolyaConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SzpiroConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 06-vojta | 32 min, 0 errors | EffectiveMordellSharpProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | SerreUniformityQuestionProvedWA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | VojtaConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 07-polynomial-values | 28 min, 0 errors | FueterPolyaConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | PolynomialValuesProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | PolynomialValuesProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SerreUniformityQuestionProvedWD | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 08-uniform-mordell-count | 28 min, 0 errors | SerreUniformityQuestionProvedWC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | UniformMordellCountProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformMordellCountSharpProvedM | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 09-bombieri-lang-heights-explicit | 26 min, 0 errors | BombieriLangHeightsProvedD | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 10-szpiro-over-rationals | 25 min, 0 errors | SzpiroConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | SzpiroConjectureSharpProvedQ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 11-abc-roth-subspace-class-groups | 31 min, 0 errors | AbcInequalityRationalsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | ClassGroupsAndFieldsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveRothProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveSubspaceProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | MordellPlaneCurvesProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 12-four-term-equation | 29 min, 0 errors | FourTermEquationProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 13-abc-number-fields | 21 min, 0 errors | AbcInequalityFieldsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | AbcInequalityRelativeProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 14-l-function-zeros | 37 min, 0 errors | ArtinHolomorphyProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | DedekindConjectureProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | DedekindConjectureProvedE | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ExtendedRiemannHypothesisProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 15-zilber-pink | 59 min, 0 errors | ZilberPinkConjectureProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | ZilberPinkHeightsProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |

## The further theorems

The README lists 62 theorems that the source proves outside the 41 published statements
([Further theorems in the source](README.md#further-theorems-in-the-source)). 61 of them lie in modules that the
proof files of their projects import, so the builds and the whole-closure replays above cover them, and
`#print axioms` in the built projects shows that each depends only on `propext`, `Classical.choice` and
`Quot.sound` ([`tools/extras/`](tools/extras/)). The other one, the abc conjecture in its classical form, is the
theorem of project 15's root file `Main.lean`, which no proof file imports; it is compiled in the run of
project 15 (see [Files that no proof file imports](#files-that-no-proof-file-imports)).

For 60 of the 62 [`further/`](further/) has a standalone statement over Mathlib alone, a challenge and a
bridge that proves the challenge from the source's theorem. For each, the statement was compiled against Mathlib
alone and the bridge against the built project, with the options the lakefile gives the project's `Statements`
library; `#print axioms` of each bridge theorem shows the three standard axioms only.

The eight per-target checks of [What was checked](#what-was-checked) were then run on them as on the published
statements: the challenge compiled against the pristine Mathlib and exported; the bridge compiled in a copy of
the built project and exported; and the two exports checked by the same eight checkers. The whole-closure replays
were not repeated; for the 61 theorems in modules that the proof files import, the replays of their projects
already cover the source's proof. All 60 have been
through these checks, and all 480 checks pass.

For the 13 statements of project 01, nanoda was run on one thread instead of 32. With several threads it stops
with a stack overflow in a worker thread on three of the exports (`UniformPreperiodicPoints`, `UniformSmallPoints`,
`DynamicalHeightGap`): its worker threads have a fixed stack, while with one thread it checks on its main stack,
which is unlimited in these runs. For those three statements `lake comparator`, which starts nanoda itself (with
four threads), stopped for the same reason in its first run, after its other kernels had accepted. It was run again
with nanoda started on one thread and nothing else changed, and passed; the logs of both runs are with the other
logs on the verification site.

| Project | Statement | con-leche | con-leche-compare | con-ron | con-ron-compare | nanoda | lean-default | lean-paranoid | judge |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 01-torsion-lang-silverman-shafarevich | [`AbelianVarietyEndomorphismRings`](further/statements/AbelianVarietyEndomorphismRings.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AbelianVarietyPeriodData`](further/statements/AbelianVarietyPeriodData.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`DynamicalHeightGap`](further/statements/DynamicalHeightGap.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`EllipticTorsionPolynomialBound`](further/statements/EllipticTorsionPolynomialBound.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`HeightGapFromSmallPoints`](further/statements/HeightGapFromSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`HeightGapProjectiveLine`](further/statements/HeightGapProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PreperiodicFromSmallPoints`](further/statements/PreperiodicFromSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PreperiodicPointsProjectiveLine`](further/statements/PreperiodicPointsProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RamanujanSystemTranscendence`](further/statements/RamanujanSystemTranscendence.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ResolutionOfSingularities`](further/statements/ResolutionOfSingularities.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SmallPointsProjectiveLine`](further/statements/SmallPointsProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`UniformPreperiodicPoints`](further/statements/UniformPreperiodicPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`UniformSmallPoints`](further/statements/UniformSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 03-effective-mordell-skolem-ridout | [`IntegralPointsNumberFields`](further/statements/IntegralPointsNumberFields.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsGeneralPosition`](further/statements/RationalDistanceSetsGeneralPosition.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsLineOrCircle`](further/statements/RationalDistanceSetsLineOrCircle.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsNearLineOrCircle`](further/statements/RationalDistanceSetsNearLineOrCircle.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 05-szpiro-fueter-polya-faltings-cosets | [`AnchoredRationalDistance`](further/statements/AnchoredRationalDistance.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AnchoredRationalDistanceHeight`](further/statements/AnchoredRationalDistanceHeight.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AsymptoticFermat`](further/statements/AsymptoticFermat.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AsymptoticFermatCoefficients`](further/statements/AsymptoticFermatCoefficients.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiMultiplicationDefinable`](further/statements/BuchiMultiplicationDefinable.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiProblem`](further/statements/BuchiProblem.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiSquaringDefinable`](further/statements/BuchiSquaringDefinable.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`CubicSquareProgressions`](further/statements/CubicSquareProgressions.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`EllipticPrimitiveDivisors`](further/statements/EllipticPrimitiveDivisors.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ExplicitAbcConsequences`](further/statements/ExplicitAbcConsequences.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`GoormaghtighEquation`](further/statements/GoormaghtighEquation.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`IntegralMultiples`](further/statements/IntegralMultiples.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`MonicPowerValues`](further/statements/MonicPowerValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PerfectPowerProgressions`](further/statements/PerfectPowerProgressions.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesBoxes`](further/statements/PowerFreeValuesBoxes.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesDyadic`](further/statements/PowerFreeValuesDyadic.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesPowerSaving`](further/statements/PowerFreeValuesPowerSaving.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesShortIntervals`](further/statements/PowerFreeValuesShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerfulValues`](further/statements/PowerfulValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SIntegralMultiples`](further/statements/SIntegralMultiples.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SeparableSquareValues`](further/statements/SeparableSquareValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquareValues`](further/statements/SquareValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeInShortIntervals`](further/statements/SquarefreeInShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeShortIntervals`](further/statements/SquarefreeShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeValuesAtPrimes`](further/statements/SquarefreeValuesAtPrimes.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 07-polynomial-values | [`FreyMazurNumberFields`](further/statements/FreyMazurNumberFields.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`FreyMazurRationals`](further/statements/FreyMazurRationals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`IntegralPointsCount`](further/statements/IntegralPointsCount.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SIntegralPointsCount`](further/statements/SIntegralPointsCount.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SerreUniformityAndFreyMazur`](further/statements/SerreUniformityAndFreyMazur.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 08-uniform-mordell-count | [`RationalDistanceSetsGeneralPositionVariant`](further/statements/RationalDistanceSetsGeneralPositionVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsLineOrCircleVariant`](further/statements/RationalDistanceSetsLineOrCircleVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsNearLineOrCircleVariant`](further/statements/RationalDistanceSetsNearLineOrCircleVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 11-abc-roth-subspace-class-groups | [`ManyTermAbc`](further/statements/ManyTermAbc.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 12-four-term-equation | [`FourTermMixedExponents`](further/statements/FourTermMixedExponents.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`LowGenusFermatCurves`](further/statements/LowGenusFermatCurves.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`OcticEqualSums`](further/statements/OcticEqualSums.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PlaneOcticGeometry`](further/statements/PlaneOcticGeometry.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SevenFullHeights`](further/statements/SevenFullHeights.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SevenFullSums`](further/statements/SevenFullSums.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 14-l-function-zeros | [`ArtinGeneralizedRiemannHypothesis`](further/statements/ArtinGeneralizedRiemannHypothesis.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ArtinRegularizedHolomorphy`](further/statements/ArtinRegularizedHolomorphy.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 15-zilber-pink | [`AbcConjecture`](further/statements/AbcConjecture.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

## Files that no proof file imports

154 of the 100,481 Lean files are not imported by any proof file
([`names/unimported-files.tsv`](names/unimported-files.tsv)):

* 137 library files, 117 in project 14 and 20 in project 15, and the root file `Main.lean` of project 15, which
  states the abc conjecture in its classical form and proves it from one of those 20 files. The lakefiles of
  these two projects list every file among the default targets. In their runs the build of the proof files was
  therefore followed by a plain `lake build`, which compiled the remaining files with no errors: 117 in project
  14 (6,525 modules in all) and 21 in project 15 (12,611 in all). Every Lean file of the two projects is
  compiled in the runs reported above. The per-target checks and the replays concern the proof files and what
  they import, as in the other projects;
* the 16 root files `Main.lean` and `Main2.lean` of projects 01–13, which consist of `import` lines for proof
  files of their project, all of them built.

Lean records no references for a file it does not build, and the builds from which the names were applied were
builds of the proof files. In the unimported files the names were therefore applied from the text alone, and
compiling them is what checks the result. Twice that found references which went, through a namespace that had
been renamed, to a declaration that itself lives in such a file, and had kept the namespace's earlier word:

* on 16 December, three lines:
  `14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinLSeries.lean` (line 8; the file is now
  `RayClassGRHOfERH.lean`),
  `15-zilber-pink/src/P/FlatIntegralEstimates/SignTypeTables/TendstoFilterGt.lean` (line 16) and
  `15-zilber-pink/src/P/GaloisGaussianGeometry/BaseGeometryExistence/FullCardIdentity.lean` (line 15);
* on 17 December, after the review of inherited words renamed the namespace now called `ClassFieldTheory`, nine
  references in five files of project 14 (`ArtinLSeries.lean` again, and `DeductionMap.lean`, `IdealAbsNorm2.lean`,
  `PowMemFinInf.lean` and `ToFunEqValuationBound2.lean` under `P/ClassFieldTheory/`), and one reference in
  `P/ClassFieldTheory/KummerIndexBounds/IndexDistinct.lean` that had been given the new name of an unrelated
  declaration sharing its word.

The renaming tool now resolves such references itself, all of them are part of the recorded replacements that
[`tools/check_final.py`](tools/check_final.py) applies, and the runs reported above are runs of the corrected
files, with every file of projects 14 and 15 compiled.

The declarations that these 137 library files themselves declare are in no record of Lean's builds of the proof
files, so they were not among the declarations named in step 4 or reviewed on 17 December in step 5 of
[How this edition was made](README.md#how-this-edition-was-made). On 18 December the twelve of their 528
declarations whose machine-made name mentions a published result or one of the 480 reviewed words were read, and
four were renamed; the others keep the dictionary's words.

## History

The release as received (12 December 2026) passed Lean's kernels, but some independent checkers stopped on some
targets without rejecting anything; the [edits](edits/EDITS.md) remove every such stop. The edited release
(still under its coded names) was then verified with the same checks, and then the readable edition (15 December), in its
first layout and with the dictionary's words. Building the readable edition for the first time showed two things,
both fixed before those runs: module names in `open private … from` lines had to follow the new layout, and two
proofs in one file depended on the order of constant names (the twelfth edit). All 448 checks and 50 replays of
the 15 December runs passed.

On 16 December the names were made final (step 4 of [How this edition was made](README.md#how-this-edition-was-made)):
2,193 names chosen individually, by reading each declaration or from the published statements, and reviewed
twice, with files and directories renamed to match.
Nothing but names, paths and the spacing that follows from them changed ([`tools/check_final.py`](tools/check_final.py)
reproduces every Lean file of this repository from the release, the edited files and the published tables), and
the whole verification was repeated on those files; all 448 checks and 50 replays passed. As a further check on the renaming, the
constants of each final build were matched with those of the build of the edited release: in every project each
constant corresponds to exactly one, of the same kind and in the same file at the same lines. The exceptions are
the edited files, where lines moved and one lemma was added, and three theorems of project 01 that two files both
state (Lean keeps one copy, and which one depends on the order of imports).

Projects 14 and 15 were first run from those files with three lines still uncorrected in files that no proof
file imports (see above); those runs, which built only what the proof files import, passed every check. Both
projects were then run again from the corrected files, with the additional `lake build` of every file.

On 17 December the names were reviewed again (step 5 of
[How this edition was made](README.md#how-this-edition-was-made)): 1,246 declarations, namespaces and fields
that carried a word written for another declaration were renamed, 1,044 were confirmed, and the names that depend
on them, the local names, 397 file names and project 12's own words followed. Again nothing but names, paths and
spacing changed, and [`tools/check_final.py`](tools/check_final.py) reproduces every Lean file from the release
and the tables. The whole verification was then repeated on the new files, for the 41 published statements and
for the 60 further theorems: the results above. The first builds of the new files found three faults of the
renaming tool, all corrected before the runs reported here: in project 15 a continuation line moved to the right
that no longer continued anything, and one use of a renamed local name written with a postfix symbol attached;
and in project 14 the references in files that no proof file imports described above. Eight of the standalone
statements of the further theorems copy a definition that this review renamed in the source (`evalVec`); the
copies and their bridges follow, so those eight statements and their exports differ from the ones checked on
16 December. The matching of constants was repeated too, with the outcome of 16 December: each of the
2,126,662 constants of the 15 new builds corresponds to exactly one constant of the build of the edited release,
of the same kind and in the same file at the same lines, with the same exceptions (the edited files and the
three doubly stated theorems of project 01). 2,124,093 of them are found by name through the name tables; the
others are names that Lean generates, found by position or through their parent, among them 96 instances whose
generated names spell out a type that was renamed.
