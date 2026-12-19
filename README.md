# Alpöge–Anonymous–Claude Lean proofs: readable edition

Lean proofs of 41 published statements in arithmetic geometry and number theory (Mordell, Faltings, Vojta,
Bombieri–Lang, abc, Szpiro, Roth, Schmidt subspace, Serre uniformity, Zilber–Pink, the extended Riemann hypothesis
and others), against Lean **v4.34.1** and Mathlib **d13f23b723b8a846827a245b89c10fc7d3f11612**.

The proofs were released on 12 December 2026 as 14 archives in which every identifier and module name of the
development is a code such as `w911996` or `P.M00010`; those archives are kept unchanged in
[`original/`](original/). The 41 statements were announced by Levent Alpöge on
7 December 2026 and published as Lean files at <https://alpo.ge/statements_only.tar.gz>; a copy is in
[`statements/`](statements/). This repository is a readable edition of the proofs:

* every coded identifier and module name is replaced by a readable one ([`names/`](names/)). For 4,902
  declarations, namespaces and fields a name was chosen individually ([`names/renames.tsv`](names/renames.tsv)):
  504 are the names the published statements give to the same definitions, and the others were chosen by reading
  the declaration and what it is used for, each with a written description. All other names are machine-made: a
  dictionary assigns one word to each of the release's 282,317 codes, inferred mostly from a declaration's
  signature or a variable's role. A code stands for a spelling, and the source uses one spelling for unrelated
  things, so a machine-made word can fit one declaration better than another;
* a small number of proofs are edited so that every independent proof checker accepts them, without changing any
  statement ([`edits/`](edits/EDITS.md));
* the files are reorganised into directories of related files, by their import structure; each module of the
  release has one path, the same in every project that contains it
  ([`names/final-modules.tsv`](names/final-modules.tsv)), and the directories are described in
  [`names/directories.tsv`](names/directories.tsv);
* 60 further theorems that the source proves beyond the 41 statements are given standalone statements over
  Mathlib alone, each with a challenge file and a proof of the challenge from the source
  ([`further/`](further/); see [Further theorems in the source](#further-theorems-in-the-source)). Some of them
  imply statements of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), among them
  Büchi's problem and a negative answer to the Erdős–Ulam problem, and so do two of the 41 statements
  (`AbcInequalityRationals` implies the abc conjecture and `ExtendedRiemannHypothesis` the Extended Riemann
  Hypothesis, as Formal Conjectures states them);
  [`further/formal-conjectures/`](further/formal-conjectures/) has Lean files that prove these implications;
* an interactive explorer lets you start from any of the 41 statements and browse everything its proof depends
  on: <https://math.mit.edu/~drew/alpoge-anon-claude/explorer/> (its files are in [`explorer/`](explorer/)).

Every project was built, and every proof checked by several independent checkers, from this repository's files as
they stood on 17 December; all of those checks pass (see [Verification](#verification)). **Draft of 18 December:
the names changed since then (step 5 of [How this edition was made](#how-this-edition-was-made)) have not yet
been built and checked. The verification will be repeated on the present files.**

## Contents

| Directory | |
| --- | --- |
| [`projects/`](projects/) | the 15 Lake projects (the release's own project structure, one build each) |
| [`statements/`](statements/) | the 41 statements as published on 7 December 2026, unchanged |
| [`further/`](further/) | standalone statements, challenges and bridges for 60 further theorems that the source proves, and bridges from some of them and from two of the 41 statements to Formal Conjectures statements (written for this edition; see [Further theorems in the source](#further-theorems-in-the-source)) |
| [`original/`](original/) | the 14 archives as released, with their SHA-256 sums |
| [`edits/`](edits/EDITS.md) | what was edited and why, the edited files as they were before the final renaming, and the whole change as a patch |
| [`VERIFICATION.md`](VERIFICATION.md) | how every project was built and checked, and the results |
| [`explorer/`](explorer/) | the files of the explorer, a static web page hosted at <https://math.mit.edu/~drew/alpoge-anon-claude/explorer/> (see [below](#the-explorer)) |
| [`names/`](names/) | the name tables: the edition's dictionary, the chosen names with descriptions, the module paths and directory names, and the record of every replacement (see [`names/README.md`](names/README.md)) |
| [`tools/`](tools/) | the scripts that produced this tree from the archives |

## The statements and their proofs

The published statements are in [`statements/`](statements/). Each project has, in `src/Statements/`, its own
copies of the statement files it uses (the published files without their placeholder
`theorem statement : Statement := sorry`; see [`statements/README.md`](statements/README.md)) and the proof files: a proof file
`XProved*.lean` ends with a theorem whose type is the published statement `X.Statement`, or one of its named parts.
Some statements are proved in parts, in different projects. "explore" opens the proof in the
[explorer](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/).

| Published statement | Proved in |
| --- | --- |
| [AbcInequalityFields](statements/AbcInequalityFields.lean) | [whole statement](projects/13-abc-number-fields/src/Statements/AbcInequalityFieldsProved.lean) (13) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=AbcInequalityFields) |
| [AbcInequalityRationals](statements/AbcInequalityRationals.lean) | [whole statement](projects/11-abc-roth-subspace-class-groups/src/Statements/AbcInequalityRationalsProved.lean) (11) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=AbcInequalityRationals) |
| [AbcInequalityRelative](statements/AbcInequalityRelative.lean) | [AllDegrees](projects/02-sharp-mordell-faltings-bmy/src/Statements/AbcInequalityRelativeProvedB.lean) (02) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=AbcInequalityRelative.AllDegrees)<br>[RelativeForm](projects/13-abc-number-fields/src/Statements/AbcInequalityRelativeProvedA.lean) (13) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=AbcInequalityRelative.RelativeForm) |
| [ArtinHolomorphy](statements/ArtinHolomorphy.lean) | [whole statement](projects/14-l-function-zeros/src/Statements/ArtinHolomorphyProved.lean) (14) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ArtinHolomorphy) |
| [BogomolovMiyaokaYau](statements/BogomolovMiyaokaYau.lean) | [whole statement](projects/02-sharp-mordell-faltings-bmy/src/Statements/BogomolovMiyaokaYauProved.lean) (02) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BogomolovMiyaokaYau) |
| [BombieriLangConjecture](statements/BombieriLangConjecture.lean) | [LangVojtaFiniteness](projects/01-torsion-lang-silverman-shafarevich/src/Statements/BombieriLangConjectureProvedB.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangConjecture.LangVojtaFiniteness)<br>[BombieriLangBound](projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/BombieriLangConjectureProvedA.lean) (05) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangConjecture.BombieriLangBound) |
| [BombieriLangHeights](statements/BombieriLangHeights.lean) | [FromEquations](projects/04-bombieri-lang-heights-hypersurfaces/src/Statements/BombieriLangHeightsProvedA.lean) (04) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangHeights.FromEquations)<br>[WithForms](projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/BombieriLangHeightsProvedC.lean) (05) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangHeights.WithForms)<br>[ExplicitlyComputed](projects/09-bombieri-lang-heights-explicit/src/Statements/BombieriLangHeightsProvedD.lean) (09) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangHeights.ExplicitlyComputed) |
| [BombieriLangHypersurface](statements/BombieriLangHypersurface.lean) | [whole statement](projects/04-bombieri-lang-heights-hypersurfaces/src/Statements/BombieriLangHypersurfaceProved.lean) (04) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangHypersurface) |
| [ClassGroupsAndFields](statements/ClassGroupsAndFields.lean) | [whole statement](projects/11-abc-roth-subspace-class-groups/src/Statements/ClassGroupsAndFieldsProved.lean) (11) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ClassGroupsAndFields) |
| [DedekindConjecture](statements/DedekindConjecture.lean) | [Quotient](projects/14-l-function-zeros/src/Statements/DedekindConjectureProvedC.lean) (14) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=DedekindConjecture.Quotient)<br>[Compositum](projects/14-l-function-zeros/src/Statements/DedekindConjectureProvedE.lean) (14) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=DedekindConjecture.Compositum) |
| [EffectiveFaltings](statements/EffectiveFaltings.lean) | [whole statement](projects/02-sharp-mordell-faltings-bmy/src/Statements/EffectiveFaltingsProved.lean) (02) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveFaltings) |
| [EffectiveFaltingsCosets](statements/EffectiveFaltingsCosets.lean) | [AckermannBounds · CutOutInWeight](projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/EffectiveFaltingsCosetsProved.lean) (05) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveFaltingsCosets) |
| [EffectiveMordell](statements/EffectiveMordell.lean) | [JointStatement](projects/03-effective-mordell-skolem-ridout/src/Statements/EffectiveMordellProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveMordell) |
| [EffectiveMordellSharp](statements/EffectiveMordellSharp.lean) | [Special](projects/03-effective-mordell-skolem-ridout/src/Statements/EffectiveMordellSharpProvedA.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveMordellSharp.Special)<br>[AllDegrees](projects/06-vojta/src/Statements/EffectiveMordellSharpProvedB.lean) (06) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveMordellSharp.AllDegrees) |
| [EffectiveRidout](statements/EffectiveRidout.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/EffectiveRidoutProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveRidout) |
| [EffectiveRoth](statements/EffectiveRoth.lean) | [whole statement](projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveRothProved.lean) (11) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveRoth) |
| [EffectiveShafarevich](statements/EffectiveShafarevich.lean) | [whole statement](projects/02-sharp-mordell-faltings-bmy/src/Statements/EffectiveShafarevichProved.lean) (02) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveShafarevich) |
| [EffectiveSubspace](statements/EffectiveSubspace.lean) | [whole statement](projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspaceProved.lean) (11) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveSubspace) |
| [ErdosSzemeredi](statements/ErdosSzemeredi.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/ErdosSzemerediProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ErdosSzemeredi) |
| [ExtendedRiemannHypothesis](statements/ExtendedRiemannHypothesis.lean) | [whole statement](projects/14-l-function-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean) (14) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ExtendedRiemannHypothesis) |
| [FourTermEquation](statements/FourTermEquation.lean) | [Bound](projects/12-four-term-equation/src/Statements/FourTermEquationProvedA.lean) (12) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation) |
| [FueterPolyaConjecture](statements/FueterPolyaConjecture.lean) | [RationalCase](projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/FueterPolyaConjectureProvedB.lean) (05) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FueterPolyaConjecture.RationalCase)<br>[IntegerStatement](projects/07-polynomial-values/src/Statements/FueterPolyaConjectureProvedA.lean) (07) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FueterPolyaConjecture.IntegerStatement) |
| [FueterPolyaExplicit](statements/FueterPolyaExplicit.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/FueterPolyaExplicitProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FueterPolyaExplicit) |
| [HeightConjecture](statements/HeightConjecture.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/HeightConjectureProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=HeightConjecture) |
| [LangSilvermanConjecture](statements/LangSilvermanConjecture.lean) | [whole statement](projects/01-torsion-lang-silverman-shafarevich/src/Statements/LangSilvermanConjectureProved.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture) |
| [MordellPlaneCurves](statements/MordellPlaneCurves.lean) | [whole statement](projects/11-abc-roth-subspace-class-groups/src/Statements/MordellPlaneCurvesProved.lean) (11) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=MordellPlaneCurves) |
| [PolynomialValues](statements/PolynomialValues.lean) | [FewValues](projects/07-polynomial-values/src/Statements/PolynomialValuesProvedA.lean) (07) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=PolynomialValues.FewValues)<br>[Sectors](projects/07-polynomial-values/src/Statements/PolynomialValuesProvedB.lean) (07) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=PolynomialValues.Sectors) |
| [SerreUniformityQuestion](statements/SerreUniformityQuestion.lean) | [StrongUniformity](projects/04-bombieri-lang-heights-hypersurfaces/src/Statements/SerreUniformityQuestionProvedWB.lean) (04) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.StrongUniformity)<br>[LargeImageAbove](projects/06-vojta/src/Statements/SerreUniformityQuestionProvedWA.lean) (06) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.LargeImageAbove)<br>[SerreUniformityRatAbove](projects/07-polynomial-values/src/Statements/SerreUniformityQuestionProvedWD.lean) (07) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.SerreUniformityRatAbove)<br>[SerreUniformity](projects/08-uniform-mordell-count/src/Statements/SerreUniformityQuestionProvedWC.lean) (08) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.SerreUniformity) |
| [ShafarevichVarieties](statements/ShafarevichVarieties.lean) | [Hypersurfaces](projects/01-torsion-lang-silverman-shafarevich/src/Statements/ShafarevichVarietiesProvedA.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ShafarevichVarieties.Hypersurfaces)<br>[Varieties](projects/01-torsion-lang-silverman-shafarevich/src/Statements/ShafarevichVarietiesProvedB.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ShafarevichVarieties.Varieties) |
| [SharpMordellConjecture](statements/SharpMordellConjecture.lean) | [whole statement](projects/02-sharp-mordell-faltings-bmy/src/Statements/SharpMordellConjectureProved.lean) (02) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SharpMordellConjecture) |
| [SkolemPositivity](statements/SkolemPositivity.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/SkolemPositivityProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SkolemPositivity) |
| [SkolemProblem](statements/SkolemProblem.lean) | [whole statement](projects/03-effective-mordell-skolem-ridout/src/Statements/SkolemProblemProved.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SkolemProblem) |
| [SzpiroConjecture](statements/SzpiroConjecture.lean) | [OverField](projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/SzpiroConjectureProvedA.lean) (05) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField)<br>[OverRationals](projects/10-szpiro-over-rationals/src/Statements/SzpiroConjectureProvedB.lean) (10) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverRationals) |
| [SzpiroConjectureSharp](statements/SzpiroConjectureSharp.lean) | [OverField](projects/01-torsion-lang-silverman-shafarevich/src/Statements/SzpiroConjectureSharpProvedF.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjectureSharp.OverField)<br>[OverRationals](projects/10-szpiro-over-rationals/src/Statements/SzpiroConjectureSharpProvedQ.lean) (10) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjectureSharp.OverRationals) |
| [TorsionConjecture](statements/TorsionConjecture.lean) | [whole statement](projects/01-torsion-lang-silverman-shafarevich/src/Statements/TorsionConjectureProved.lean) (01) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=TorsionConjecture) |
| [UniformBombieriLang](statements/UniformBombieriLang.lean) | [whole statement](projects/04-bombieri-lang-heights-hypersurfaces/src/Statements/UniformBombieriLangProved.lean) (04) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformBombieriLang) |
| [UniformMordellCount](statements/UniformMordellCount.lean) | [whole statement](projects/08-uniform-mordell-count/src/Statements/UniformMordellCountProved.lean) (08) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCount) |
| [UniformMordellCountSharp](statements/UniformMordellCountSharp.lean) | [Count](projects/03-effective-mordell-skolem-ridout/src/Statements/UniformMordellCountSharpProvedC.lean) (03) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Count)<br>[Model](projects/08-uniform-mordell-count/src/Statements/UniformMordellCountSharpProvedM.lean) (08) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Model) |
| [VojtaConjecture](statements/VojtaConjecture.lean) | [whole statement](projects/06-vojta/src/Statements/VojtaConjectureProved.lean) (06) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=VojtaConjecture) |
| [ZilberPinkConjecture](statements/ZilberPinkConjecture.lean) | [whole statement](projects/15-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean) (15) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ZilberPinkConjecture) |
| [ZilberPinkHeights](statements/ZilberPinkHeights.lean) | [whole statement](projects/15-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean) (15) · [explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ZilberPinkHeights) |

## Further theorems in the source

The source also proves theorems that are not among the 41 published statements; among them are uniform bounds for
the preperiodic points of endomorphisms of projective space, Frey–Mazur over ℚ with an explicit bound, bounds for
rational-distance sets in the plane, and Büchi's problem over ℤ. In the final renaming they, and the propositions
they prove, were given names. They are listed below, with these caveats:

* they were not announced by the authors as results;
* in the source, what they say rests on definitions internal to it. For 60 of them [`further/`](further/) has a
  standalone statement over Mathlib alone, written for this edition by copying the definitions the
  statement needs, together with a challenge file and a proof of the challenge from the source's theorem. The
  choice of what to state is this edition's, not the authors';
* they are compiled and checked in the verification of their projects, and each depends only on Lean's three
  standard axioms. The 60 with standalone statements were also checked against those statements, by the same
  checkers as the 41 published statements ([`VERIFICATION.md`](VERIFICATION.md#the-further-theorems)).

Each entry gives the standalone statement, where there is one, then what the theorem says, then the theorem of
the source and its project, numbered as in [The projects](#the-projects) and linked to the file. "explore" opens the
theorem in the [explorer](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/), inside the proof of one of the
41 statements whose proof file imports it. The descriptions
are taken from [`names/renames.tsv`](names/renames.tsv), with a few remarks on hypotheses and scope; like all
those descriptions they are editorial summaries, not the authors', and the Lean text is the authority. Each theorem
is a closed proposition, without hypotheses, unless its entry says otherwise. Four of the theorems are used by some
of the 56 proofs, as their entries say; the others by none.

**Preperiodic points of endomorphisms of projective space**

* [`UniformSmallPoints`](further/statements/UniformSmallPoints.lean). Proves Small: over every number field K, at most B points of P^N(K) have canonical height ≤ 1/B for a degree-δ ≥ 2 endomorphism of P^N, B = ack 7 (N + δ + [K:ℚ]), independently of the coefficients of f and of disc K. *Source:* `SmallPointsDescent.small`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=SmallPointsDescent.small)).
* [`UniformPreperiodicPoints`](further/statements/UniformPreperiodicPoints.lean). Proves Uniform: a degree-δ ≥ 2 endomorphism of P^N over a number field K has at most ack 7 (N + δ + [K:ℚ]) preperiodic K-points, independently of its coefficients and of disc K. *Source:* `SmallPointsDescent.uniform`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=SmallPointsDescent.uniform)).
* [`DynamicalHeightGap`](further/statements/DynamicalHeightGap.lean). Proves HeightGap: every non-preperiodic point of P^N(K) has canonical height > 1/(B · δ^B), B = ack 7 (N + δ + [K:ℚ]). *Source:* `SmallPointsDescent.heightGap`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=SmallPointsDescent.heightGap)).
* [`PreperiodicFromSmallPoints`](further/statements/PreperiodicFromSmallPoints.lean). Small → Uniform: a preperiodic point has canonical height 0, so the small-point bound also bounds the preperiodic points. Hypothesis: `Small` (an implication). *Source:* `SmallPointsDescent.Z.uniform`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/TranscendenceValuations/AckermannDegreeBounds/AckMonoRightAck.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=SmallPointsDescent.Z.uniform)).
* [`HeightGapFromSmallPoints`](further/statements/HeightGapFromSmallPoints.lean). Small → HeightGap: if x is not preperiodic, its first B+1 iterates are distinct points of canonical height δ^j · canon(x), so B · δ^B · canon(x) ≤ 1 would contradict Small. Hypothesis: `Small` (an implication). *Source:* `SmallPointsDescent.Z.heightGap`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/TranscendenceValuations/AckermannDegreeBounds/AckMonoRightAck.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=SmallPointsDescent.Z.heightGap)).
* [`SmallPointsProjectiveLine`](further/statements/SmallPointsProjectiveLine.lean). Proves SmallPointsPolyBound: on P^1 over K, at most T_4((16de)^300) · [K:ℚ]^1080 points have canonical height ≤ size f divided by that number. *Source:* `ProjectiveLineBounds.smallPointsPolyBound`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=ProjectiveLineBounds.smallPointsPolyBound)).
* [`PreperiodicPointsProjectiveLine`](further/statements/PreperiodicPointsProjectiveLine.lean). Proves PreperiodicPolyBound: a degree-de ≥ 2 endomorphism of P^1 over K has at most T_4((16de)^300) · [K:ℚ]^1080 preperiodic K-points (T_0(x) = x, T_{i+1}(x) = 2^T_i(x)). *Source:* `ProjectiveLineBounds.preperiodicPolyBound`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=ProjectiveLineBounds.preperiodicPolyBound)).
* [`EllipticTorsionPolynomialBound`](further/statements/EllipticTorsionPolynomialBound.lean). Proves EllipticTorsionPolyBound: an elliptic curve over a number field K has at most T_4(64^300) · [K:ℚ]^1080 torsion points. *Source:* `ProjectiveLineBounds.ellipticTorsionPolyBound`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=ProjectiveLineBounds.ellipticTorsionPolyBound)).
* [`HeightGapProjectiveLine`](further/statements/HeightGapProjectiveLine.lean). Proves HeightGapPolyBound: non-preperiodic points of P^1(K) have canonical height ≥ size f / de^(T_4((16de)^300) · [K:ℚ]^1080). *Source:* `ProjectiveLineBounds.heightGapPolyBound`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=LangSilvermanConjecture#d=ProjectiveLineBounds.heightGapPolyBound)).

**Frey–Mazur**

* [`FreyMazurRationals`](further/statements/FreyMazurRationals.lean). Proves FreyMazurRatAbove (2^2^161): for every prime p > 2^(2^161), elliptic curves over ℚ with isomorphic mod-p Galois modules are related by a Galois-equivariant finite-kernel map with rational x-coordinate formula. *Source:* `freyMazurRatAbove`, project [07](projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/RationalTheorems.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.SerreUniformityRatAbove#d=freyMazurRatAbove)).
* [`SerreUniformityAndFreyMazur`](further/statements/SerreUniformityAndFreyMazur.lean). From hypotheses 12·5 + 90 = k and k + 11 = l (so k = 150, l = 161): SerreUniformityRatAbove (2^2^l) ∧ FreyMazurRatAbove (2^2^l). Used by 1 of the 56 proofs. *Source:* `Arithmetic.EllipticCurveBounds.GaloisImageBounds.serreAndFreyMazurRatAbove`, project [07](projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/RationalTheorems.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.SerreUniformityRatAbove#d=Arithmetic.EllipticCurveBounds.GaloisImageBounds.serreAndFreyMazurRatAbove)).
* [`FreyMazurNumberFields`](further/statements/FreyMazurNumberFields.lean). Proves FreyMazurOverNumberFields: explicit Frey–Mazur over every number field F for p > (2^2^(17500·2^[F:ℚ]) · |disc F|)^(1920·[F:ℚ]). *Source:* `freyMazurOverNumberFields`, projects [04](projects/04-bombieri-lang-heights-hypersurfaces/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/NumberFieldTheorem.lean), [07](projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/NumberFieldTheorem.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SerreUniformityQuestion.SerreUniformityRatAbove#d=freyMazurOverNumberFields)).

**Abelian varieties: endomorphism rings and period data**

* [`AbelianVarietyEndomorphismRings`](further/statements/AbelianVarietyEndomorphismRings.lean). Proves UniformEndRings: for given dimension g and degree bound d, one list of at most (ad)^a subrings of M_2g(ℤ), a = ack 6 (g+9), contains the endomorphism rings over K and over ℚ̄ of every g-dimensional abelian variety over a number field of degree ≤ d. *Source:* `TorsionPoints.uniformEndRings`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/EffectiveAbelianVarieties/UniformTorsionBounds/TorsionConjecture.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=TorsionConjecture#d=TorsionPoints.uniformEndRings)).
* [`AbelianVarietyPeriodData`](further/statements/AbelianVarietyPeriodData.lean). Proves UniformPeriodData: finitely many (at most (ad)^a, a = ack 6 (g+9)) bounded pairs (Lie hull of the complex structure, Riemann form) occur in period coordinates of g-dimensional abelian varieties over number fields of degree ≤ d. *Source:* `TorsionPoints.uniformPeriodData`, project [01](projects/01-torsion-lang-silverman-shafarevich/src/P/EffectiveAbelianVarieties/UniformTorsionBounds/TorsionConjecture.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=TorsionConjecture#d=TorsionPoints.uniformPeriodData)).

**Rational-distance sets in the plane**

* [`RationalDistanceSetsLineOrCircle`](further/statements/RationalDistanceSetsLineOrCircle.lean). Proves RationalDistanceLineOrCircle (ack 12 5): a planar set with all distances rational and more than ack 12 5 points has all but ≤ 4 points on a line or all but ≤ 3 on a circle. *Source:* `Arithmetic.CurveAndDistanceBounds.rationalDistance_lineOrCircle`, project [03](projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Count#d=Arithmetic.CurveAndDistanceBounds.rationalDistance_lineOrCircle)).
* [`RationalDistanceSetsNearLineOrCircle`](further/statements/RationalDistanceSetsNearLineOrCircle.lean). Proves RationalDistanceNearLineOrCircle (ack 12 5) (the IsSquareCosphericalTheory statement). *Source:* `Arithmetic.CurveAndDistanceBounds.rationalDistance_nearLineOrCircle`, project [03](projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Count#d=Arithmetic.CurveAndDistanceBounds.rationalDistance_nearLineOrCircle)).
* [`RationalDistanceSetsGeneralPosition`](further/statements/RationalDistanceSetsGeneralPosition.lean). Proves RationalDistanceGeneralPosition (ack 12 5): a planar rational-distance set with no three points collinear and no four concyclic has at most ack 12 5 points. *Source:* `Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition`, project [03](projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Count#d=Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition)).
* [`RationalDistanceSetsLineOrCircleVariant`](further/statements/RationalDistanceSetsLineOrCircleVariant.lean). Proves RationalDistanceLineOrCircle (degreeBound 0 (an explicit Ackermann-type number)): a planar set with all distances rational and more than degreeBound 0 (an explicit Ackermann-type number) points has all but ≤ 4 points on a line or all but ≤ 3 on a circle. *Source:* `Arithmetic.CurveBounds.rationalDistance_lineOrCircle`, project [08](projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCount#d=Arithmetic.CurveBounds.rationalDistance_lineOrCircle)).
* [`RationalDistanceSetsNearLineOrCircleVariant`](further/statements/RationalDistanceSetsNearLineOrCircleVariant.lean). Proves RationalDistanceNearLineOrCircle (degreeBound 0 (an explicit Ackermann-type number)) (the IsSquareCosphericalTheory statement). *Source:* `Arithmetic.CurveBounds.rationalDistance_nearLineOrCircle`, project [08](projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCount#d=Arithmetic.CurveBounds.rationalDistance_nearLineOrCircle)).
* [`RationalDistanceSetsGeneralPositionVariant`](further/statements/RationalDistanceSetsGeneralPositionVariant.lean). Proves RationalDistanceGeneralPosition (degreeBound 0 (an explicit Ackermann-type number)): a planar rational-distance set with no three points collinear and no four concyclic has at most degreeBound 0 (an explicit Ackermann-type number) points. *Source:* `Arithmetic.CurveBounds.rationalDistance_generalPosition`, project [08](projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCount#d=Arithmetic.CurveBounds.rationalDistance_generalPosition)).
* [`AnchoredRationalDistance`](further/statements/AnchoredRationalDistance.lean). Proves AnchoredLineCircleOrHeight B ∧ AnchoredLineCircleOrCard B ∧ AnchoredOnAlgebraicCurve B ∧ AnchoredPorous B for the explicit B = rangeInProof_9 arithmeticInProof_331, i.e. g ↦ G^\[99^12](g) with G(b) = (b+2)^(b+2) + (b+1)·Σ_{e,H,d,n ≤ b} arithmeticInProof_331 e H d n. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredRationalDistance`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredRationalDistance)).
* [`AnchoredRationalDistanceHeight`](further/statements/AnchoredRationalDistanceHeight.lean). Proves the Prop AnchoredLineCircleExceptionHeight B for the same explicit B = rangeInProof_9 arithmeticInProof_331, i.e. g ↦ G^\[99^12](g) with G(b) = (b+2)^(b+2) + (b+1)·Σ_{e,H,d,n ≤ b} arithmeticInProof_331 e H d n. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredLineCircleExceptionHeight`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredLineCircleExceptionHeight)).

**Artin L-functions**

* [`ArtinGeneralizedRiemannHypothesis`](further/statements/ArtinGeneralizedRiemannHypothesis.lean). Proves RegularizedArtinGRH: for every finite-dimensional complex representation of a finite Galois group of number fields, (s − 1)^(dim V^G) L(s, ρ) is entire with all zeros in Re s > 0 on the critical line. *Source:* `ArtinLSeries.Unconditional.regularizedArtinGRH`, project [14](projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/RegularizedArtinHolomorphy.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ArtinHolomorphy#d=ArtinLSeries.Unconditional.regularizedArtinGRH)).
* [`ArtinRegularizedHolomorphy`](further/statements/ArtinRegularizedHolomorphy.lean). Proves RegularizedArtinHolomorphy: Euler factors exist and (s − 1)^(dim V^G) L(s, ρ) is entire for every finite-dimensional complex representation of a finite Galois group of number fields. Used by 2 of the 56 proofs. *Source:* `ArtinLSeries.Unconditional.regularizedArtinHolomorphy`, project [14](projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/RegularizedArtinHolomorphy.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ArtinHolomorphy#d=ArtinLSeries.Unconditional.regularizedArtinHolomorphy)).
* No standalone statement. RegularizedArtinGRH, assuming h : GaloisPrimeEstimateInputs and hq : ExistsProfileFamily. Conditional version of the theorem of the same name in `ArtinLSeries.Unconditional`. *Source:* `ArtinLSeries.ArithmeticCondition_6.regularizedArtinGRH`, project [14](projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinHolomorphy.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ArtinHolomorphy#d=ArtinLSeries.ArithmeticCondition_6.regularizedArtinGRH)).
* No standalone statement. RegularizedArtinHolomorphy, assuming h : GaloisPrimeEstimateInputs and hq : ExistsProfileFamily. Conditional version of the theorem of the same name in `ArtinLSeries.Unconditional`. Used by 2 of the 56 proofs. *Source:* `ArtinLSeries.ArithmeticCondition_6.regularizedArtinHolomorphy`, project [14](projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinHolomorphy.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=ArtinHolomorphy#d=ArtinLSeries.ArithmeticCondition_6.regularizedArtinHolomorphy)).

**Resolution of singularities**

* [`ResolutionOfSingularities`](further/statements/ResolutionOfSingularities.lean). Proves StrongResolutionOfSingularitiesCharZero: there is a resolution rule for reduced finite-type schemes over fields of characteristic 0 that is a strong resolution and is compatible with smooth morphisms and with field extensions. Used by 10 of the 56 proofs. *Source:* `FunctorialResolution.strongResolutionOfSingularitiesCharZero`, projects [01](projects/01-torsion-lang-silverman-shafarevich/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean), [02](projects/02-sharp-mordell-faltings-bmy/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean), [04](projects/04-bombieri-lang-heights-hypersurfaces/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean), [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean), [09](projects/09-bombieri-lang-heights-explicit/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=BombieriLangConjecture.LangVojtaFiniteness#d=FunctorialResolution.strongResolutionOfSingularitiesCharZero)).

**Ramanujan's differential system**

* [`RamanujanSystemTranscendence`](further/statements/RamanujanSystemTranscendence.lean). Proves RamanujanTrdegSum: for solutions of Ramanujan's system over a differential field with algebraically closed constants, trdeg(t) + trdeg(j(t)) ≥ n + 1 unless two indices have both their t-pair and j-pair algebraically dependent. *Source:* `UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum`, projects [01](projects/01-torsion-lang-silverman-shafarevich/src/P/EllipticTranscendence/UnlikelyIntersections/RamanujanTrdegSum.lean), [15](projects/15-zilber-pink/src/P/EllipticTranscendence/UnlikelyIntersections/RamanujanTrdegSum.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=TorsionConjecture#d=UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum)).

**Büchi's problem; square and power values of polynomials**

* [`BuchiProblem`](further/statements/BuchiProblem.lean). Büchi's problem over ℤ with an explicit length: BuchiBound (valueRunBound polyValueAbcConstant 2), i.e. for every M ≥ M(2) and every x : ℕ → ℤ with x(i+2)² − 2x(i+1)² + x(i)² = 2 whenever i + 2 < M, there is c ∈ ℤ with x(i)² = (i + c)² for all i < M. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.buchi_integerSquares`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.buchi_integerSquares)).
* [`PowerfulValues`](further/statements/PowerfulValues.lean). MonicPowerfulValuesBound (valueRunBound polyValueAbcConstant): for every r ≥ 1, a monic f ∈ ℤ[X] of degree r that is separable over ℚ does not take powerful values (IsPowerful; 0 and ±1 count as powerful) at all of 0, 1, …, M(r) − 1. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.monicSeparable_not_allPowerfulValues`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.monicSeparable_not_allPowerfulValues)).
* [`MonicPowerValues`](further/statements/MonicPowerValues.lean). MonicPowerValuesBound (valueRunBound polyValueAbcConstant): for every r ≥ 2, if a monic f ∈ ℤ[X] of degree r has f(i) equal to the r-th power of an integer for every i < M(r), then f = (X + c)^r for some c ∈ ℤ. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.eq_X_add_C_pow_of_rthPowerValues`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.eq_X_add_C_pow_of_rthPowerValues)).
* [`SeparableSquareValues`](further/statements/SeparableSquareValues.lean). SeparableSquareValuesBound (valueRunBound polyValueAbcConstant): for every r ≥ 1, a separable f ∈ ℚ[X] of degree r does not take square values in ℚ (0 included) at all of 0, 1, …, M(r) − 1. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separable_not_allSquareValues`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separable_not_allSquareValues)).
* [`CubicSquareProgressions`](further/statements/CubicSquareProgressions.lean). CubicSquareProgressionBound (valueRunBound polyValueAbcConstant 3): for every separable cubic g ∈ ℚ[X] and a, b ∈ ℚ with b ≠ 0, the values g(a + b·i) for i < M(3) are not all squares in ℚ, so no M(3)-term rational arithmetic progression consists of x-coordinates of points (y = 0 allowed) of y² = g(x), uniformly in g. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separableCubic_noSquareProgression`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separableCubic_noSquareProgression)).
* [`SquareValues`](further/statements/SquareValues.lean). SquareValuesBound (r ↦ (r + 1)(M(r) + 1)) with M = valueRunBound polyValueAbcConstant: a polynomial f ∈ ℚ[X] of degree ≤ r whose values at 0, 1, …, (r + 1)(M(r) + 1) − 1 are all squares in ℚ is a square in ℚ[X]; no separability or squarefreeness hypothesis and no dependence on the coefficients. *Source:* `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.isSquare_of_squareValues`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.isSquare_of_squareValues)).
* [`BuchiSquaringDefinable`](further/statements/BuchiSquaringDefinable.lean). BuchiDefinesSquaring (max (valueRunBound polyValueAbcConstant 2) 2): for every M ≥ max(M(2), 2) and x, y ∈ ℤ, y = x² iff some u with IsBuchiSequence M x u has u(0) = y. A definability statement over ℤ, not a decision procedure. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.squaring_buchiDefinable`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.squaring_buchiDefinable)).
* [`BuchiMultiplicationDefinable`](further/statements/BuchiMultiplicationDefinable.lean). BuchiDefinesProduct (max (valueRunBound polyValueAbcConstant 2) 2): for x, y, z ∈ ℤ, xy = z iff there are Büchi sequences of length max(M(2), 2) for x + y, x and y with initial terms satisfying u(0) = v(0) + w(0) + 2z. One fixed length, not every length beyond it. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.mul_buchiDefinable`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.mul_buchiDefinable)).

**Integral points and multiples of points on elliptic curves**

* [`SIntegralPointsCount`](further/statements/SIntegralPointsCount.lean). SIntegralPointsBound (ackBound14 0), with ackBound14 0 = ack 14 5: for all A, B ∈ ℤ with 4A³ + 27B² ≠ 0 and no prime p ≥ 5 with p⁴ ∣ A and p⁶ ∣ B, at most ack 14 5 points (x, y) ∈ ℚ² of y² = x³ + Ax + B have every prime factor of den x dividing 6(4A³ + 27B²). Counts affine points only. *Source:* `Arithmetic.ComputableAckLeAckTheory.sIntegralPoints_card_le`, projects [07](projects/07-polynomial-values/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean), [08](projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=PolynomialValues.FewValues#d=Arithmetic.ComputableAckLeAckTheory.sIntegralPoints_card_le)).
* [`IntegralPointsCount`](further/statements/IntegralPointsCount.lean). IntegralPointsBound (ack 14 5): for all A, B ∈ ℤ with 4A³ + 27B² ≠ 0 and gcd(A, B) dividing a power of 6, the curve y² = x³ + Ax + B has at most ack 14 5 integral points (x, y) ∈ ℤ². *Source:* `Arithmetic.ComputableAckLeAckTheory.integralPoints_card_le`, projects [07](projects/07-polynomial-values/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean), [08](projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=PolynomialValues.FewValues#d=Arithmetic.ComputableAckLeAckTheory.integralPoints_card_le)).
* [`IntegralPointsNumberFields`](further/statements/IntegralPointsNumberFields.lean). NumberFieldIntegralPointsBound (g ↦ ack 7 (g + 5)): over a number field F of degree d, for a, b, c ∈ F with c ≠ 0, ht c ≤ H and 4a³ + 27b² ≠ 0, the curve y² = x³ + ax + b has at most ack 7 (d + H + 5) points (x, y) with IsIntegralAtGoodPlaces a b c x. *Source:* `Arithmetic.CurveAndDistanceBounds.nfIntegralPoints_card_le`, project [03](projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformPointAndDistanceBounds.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=UniformMordellCountSharp.Count#d=Arithmetic.CurveAndDistanceBounds.nfIntegralPoints_card_le)).
* [`EllipticPrimitiveDivisors`](further/statements/EllipticPrimitiveDivisors.lean). EllipticPrimitiveDivisorBound (primitiveDivisorThreshold (integerConstant 49) (explicitInequalities_11 3 15)): one explicit N works for every y² = x³ + Ax + B with A, B ∈ ℤ, 4A³ + 27B² ≠ 0 and IsScalingMinimal A B, and every non-torsion P over ℚ: for each n ≥ N some prime divides xDen (nP) but no xDen (mP) with 0 < m < n. Scaling-minimality is required at every prime, 2 and 3 included. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.exists_ellipticPrimitiveDivisor`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.exists_ellipticPrimitiveDivisor)).
* [`IntegralMultiples`](further/statements/IntegralMultiples.lean). IntegralMultipleBound (integralMultipleIndexBound (integerConstant 49) (rangeInProof_25 lamIdentity_11)): for every scaling-minimal y² = x³ + Ax + B over ℤ with 4A³ + 27B² ≠ 0 and every non-torsion rational P, each n ∈ ℤ with x(nP) ∈ ℤ has |n| ≤ N, for one explicit N independent of the curve and of P. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.integralMultiples_natAbs_le`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.integralMultiples_natAbs_le)).
* [`SIntegralMultiples`](further/statements/SIntegralMultiples.lean). SIntegralMultipleBound (sIntegralMultipleConstant (integerConstant 49) (rangeInProof_44 lamIdentity_11 1 3)): for every scaling-minimal y² = x³ + Ax + B over ℤ with 4A³ + 27B² ≠ 0, non-torsion rational P, finite S ⊂ ℕ and n ∈ ℤ with IsSIntegralPoint S (nP): n² ≤ C(1 + (Σ_{p∈S} log p)/logCurveHeight A B) for one explicit C. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.sIntegralMultiples_sq_le`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.sIntegralMultiples_sq_le)).

**Power-free and squarefree values**

* [`PowerFreeValuesBoxes`](further/statements/PowerFreeValuesBoxes.lean). PowerFreeBoxBound (powerFreeBoxThreshold C): for F ∈ ℤ[x₁, …, xₙ] squarefree over ℚ with total degree ≤ e and coefficients ≤ H in absolute value, k ≥ 2, a, b ∈ ℕ and X ≥ X₀(n, e, H, k, a, b), every box ∏[loᵢ, hiᵢ] ⊆ [−X, X]ⁿ with all hiᵢ − loᵢ ≥ X^(1/(a+1)) has |#{x : F(x) nonzero and k-free} − δ·#box| ≤ #box/(b + 1), δ = inf_z ∏_{p≤z}(1 − ρ_F(p^k)/p^(kn)). *Source:* `Arithmetic.AckermannBounds.PowerFreeBoxes.powerFreeValues_boxDensity`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/ShortBoxDensity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PowerFreeBoxes.powerFreeValues_boxDensity)).
* [`SquarefreeValuesAtPrimes`](further/statements/SquarefreeValuesAtPrimes.lean). If f ∈ ℤ[X] is separable over ℚ, deg f ≥ 1 and LocallySquarefreeOnUnits f (for every prime ℓ some a with ℓ ∤ a has ℓ² ∤ f(a)), then f(p) is squarefree for infinitely many primes p. The hypotheses are explicit arguments of the theorem. Infinitude only, no asymptotic count. *Source:* `Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.infinite_prime_squarefree_eval`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/IntegerAndPrimeArguments.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.infinite_prime_squarefree_eval)).
* [`PowerFreeValuesPowerSaving`](further/statements/PowerFreeValuesPowerSaving.lean). PowerFreeCountPowerSaving (minDiscr_4 T) (arithmeticExplicitInequalities_12 T), T = abcStatementTower_4: for f ∈ ℤ[X] separable over ℚ of degree r ≥ 1 with coefficients ≤ H, k ≥ 2 and X ∈ ℕ, |#{1 ≤ m ≤ X : f(m) nonzero and k-free} − c·X| ≤ C(r, H, k)·X^(1 − θ/2), c = Σ_d μ(d)ρ_f(d^k)/d^k, θ = 1/(8r(|A(r)| + 1)), with explicit C and A. Integer arguments 1, …, X, not primes. *Source:* `Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.powerFreeValues_powerSaving`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/IntegerAndPrimeArguments.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.powerFreeValues_powerSaving)).
* [`PowerFreeValuesShortIntervals`](further/statements/PowerFreeValuesShortIntervals.lean). PowerFreeShortIntervalBound (powerFreeShortIntervalThreshold arithmeticInProof_131): for f ∈ ℤ[X] separable over ℚ with coefficients ≤ H, k ≥ 2, a, b ∈ ℕ and N ≥ N₀(deg f, H, k, a, b) with N ≤ L^(a+1) and L ≤ N, |#{m ∈ (N, N + L] : f(m) nonzero and k-free} − powerFreeDensity f k·L| ≤ L/(b + 1). *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.powerFreeValues_shortIntervals`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.powerFreeValues_shortIntervals)).
* [`PowerFreeValuesDyadic`](further/statements/PowerFreeValuesDyadic.lean). PowerFreeValueInDyadicBound (powerFreeDyadicThreshold arithmeticInProof_131): for f ∈ ℤ[X] separable over ℚ with coefficients ≤ H, k ≥ 2 and, for every prime p, some m with p^k ∤ f(m), every N ≥ N₀(deg f, H, k) has some m ∈ (N, 2N] with f(m) nonzero and k-free. *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.exists_powerFreeValue_Ioc_two_mul`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.exists_powerFreeValue_Ioc_two_mul)).
* [`SquarefreeShortIntervals`](further/statements/SquarefreeShortIntervals.lean). SquarefreeShortIntervalBound (squarefreeShortIntervalThreshold arithmeticInProof_131): for a, b ∈ ℕ and N ≥ N₀(a, b) with N ≤ L^(a+1) and L ≤ N, |#{m ∈ (N, N + L] : m squarefree} − (6/π²)L| ≤ L/(b + 1). *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.squarefree_shortIntervals`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.squarefree_shortIntervals)).
* [`SquarefreeInShortIntervals`](further/statements/SquarefreeInShortIntervals.lean). SquarefreeInShortIntervalBound (a ↦ squarefreeShortIntervalThreshold arithmeticInProof_131 a 1): for N ≥ N₀(a) with N ≤ L^(a+1) and L ≤ N, some m ∈ (N, N + L] is squarefree. *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.exists_squarefree_shortInterval`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.exists_squarefree_shortInterval)).

**Fermat curves, the plane octic and four-term equations**

* [`LowGenusFermatCurves`](further/statements/LowGenusFermatCurves.lean). LowGenusFermatClassification ∧ FermatCurveCounts: over every algebraically closed field of characteristic 0 the curves of genus ≤ 1 on Σ xᵢᴺ = 0 are exactly the lines fermatLines for N ≥ 7, N ≠ 8, and for N = 8 also the curves octicExtraCurves; fermatLines has 3N² members for every N > 0, octicExtraCurves has 384, and the two families share no curve. *Source:* `Arithmetic.PlaneOctic.lowGenusFermatCurves_classification`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.PlaneOctic.lowGenusFermatCurves_classification)).
* [`OcticEqualSums`](further/statements/OcticEqualSums.lean). OcticEqualSumsFinite: over a number field F with a finite place v where v(2) = 1 (ramification index one above 2), only finitely many points of ℙ³(F) satisfy x₀⁸ + x₁⁸ = x₂⁸ + x₃⁸ with x₀⁸ + x₁⁸ ≠ 0, x₀⁸ ≠ x₂⁸ and x₀⁸ ≠ x₃⁸. Finiteness only: no height bound. *Source:* `Arithmetic.PlaneOctic.octicEqualSums_finite`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.PlaneOctic.octicEqualSums_finite)).
* [`SevenFullSums`](further/statements/SevenFullSums.lean). SevenFullSumsInfiniteIff: for a number field F and a finite set S of finite places containing all places above 2, infinitely many a ∈ F⁴ have a₀ = 1, IsNondegenerateZeroSum a and IsSevenFullOutside S a iff y² = x³ + x + 2 has infinitely many affine F-points. *Source:* `Arithmetic.PlaneOctic.sevenFullSums_infinite_iff`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.PlaneOctic.sevenFullSums_infinite_iff)).
* [`SevenFullHeights`](further/statements/SevenFullHeights.lean). SevenFullHeightBound: for a number field F of degree d, a finite set S of finite places and a ∈ F⁴ with IsNondegenerateZeroSum a and IsSevenFullOutside S a, either IsOnOctic a or logHeight a ≤ ack 13 28·Σ_{v∈S} log N(v) + ack 13 (d + 28)·(1 + log |disc F|). *Source:* `Arithmetic.PlaneOctic.sevenFull_isOnOctic_or_logHeight_le`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.PlaneOctic.sevenFull_isOnOctic_or_logHeight_le)).
* [`PlaneOcticGeometry`](further/statements/PlaneOcticGeometry.lean). PlaneOcticParametrization ∧ OcticParamBirational ∧ PlaneOcticIrreducible: the plane octic {Σuᵢ = 0, planeOctic u = 0} is parametrized by y² = x³ + x + 2 via octicParam (plus the line through (1, 1, −2, 0)), the parametrization is birational, and the octic is irreducible with three distinct permuted copies. *Source:* `Arithmetic.PlaneOctic.planeOctic_geometry`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.PlaneOctic.planeOctic_geometry)).
* [`FourTermMixedExponents`](further/statements/FourTermMixedExponents.lean). For c, x ∈ ℤ⁴ and exponents kᵢ ≥ 7 such that the terms cᵢxᵢ^kᵢ form an IsNondegenerateZeroSum and gcd(x₀, …, x₃) = 1: |cᵢxᵢ^kᵢ| ≤ (3|c₀c₁c₂c₃|)^(ack 13 29) for each i. The hypotheses are explicit arguments of the theorem. The exponents may differ and include 8; the terms are bounded, not the exponents. *Source:* `Arithmetic.FourTermHeightBounds.fourTermMixedExponents_natAbs_le`, project [12](projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/DoubleJumpBound.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=FourTermEquation#d=Arithmetic.FourTermHeightBounds.fourTermMixedExponents_natAbs_le)).

**Fermat-type and exponential equations**

* [`AsymptoticFermatCoefficients`](further/statements/AsymptoticFermatCoefficients.lean). AsymptoticFermatCoeffBound C with C = fermatExponentBound lamIdentity_11 arithmeticExplicitInequalities_9 (rangeInProof_21 corollariesInProof_41): over every number field of degree ≤ d, if a, b ≠ 0 and n ≥ C(d)(1 + ht a + ht b), every solution of axⁿ + byⁿ = 1 has xy = 0 or both x and y roots of unity (ht = absolute logarithmic height). *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.asymptoticFermat_coeff`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.asymptoticFermat_coeff)).
* [`AsymptoticFermat`](further/statements/AsymptoticFermat.lean). AsymptoticFermatBound C (the same C(d)): for every d, every n ≥ C(d) and every number field of degree ≤ d, xⁿ + yⁿ = 1 implies xy = 0 or both x and y are roots of unity. *Source:* `Arithmetic.AckermannBounds.ExplicitConsequences.asymptoticFermat`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.ExplicitConsequences.asymptoticFermat)).
* [`GoormaghtighEquation`](further/statements/GoormaghtighEquation.lean). GoormaghtighBound (goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131)): every solution of (x^m − 1)/(x − 1) = (y^n − 1)/(y − 1) in naturals with 2 ≤ x < y and 3 ≤ n < m (stated as Σ_{i&lt;m} xⁱ = Σ_{i&lt;n} yⁱ) has x, y, m, n ≤ T for one explicit T. Effective finiteness, not a classification of the solutions. *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.goormaghtigh_bounded`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.goormaghtigh_bounded)).
* [`PerfectPowerProgressions`](further/statements/PerfectPowerProgressions.lean). If IsPerfectPowerProgression n d k y l (n, d > 0 coprime, l ≥ 2, n(n + d)⋯(n + (k − 1)d) = y^l in ℕ) and k ≥ 5 or (k = 4 and l ≥ 3), then n, d, k, y, l are all ≤ powerProgressionBound arithmeticInProof_271, one explicit bound. The hypotheses are explicit arguments of the theorem. *Source:* `Arithmetic.AckermannBounds.PolynomialValueApplications.perfectPowerProgression_bounded`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.AckermannBounds.PolynomialValueApplications.perfectPowerProgression_bounded)).

**Consequences of abc**

* [`ExplicitAbcConsequences`](further/statements/ExplicitAbcConsequences.lean). Ten explicit integer consequences of the development's abc, with tower-type constants: (1) SquarefreeGapMomentRate (squarefree gap moments converge with explicit rate); then bounds for powerful parts of products of consecutive integers, counts of consecutive powerful pairs, cube-full n with n + 2 cube-full, powerful numbers next to cube-full ones, largest prime factors of n! + b and of aⁿ + b, S-parts of polynomial values, factorials as products of close numbers; (10) NonWallSunSunBound 10 X₀: for X ≥ X₀, at least (log X)/10 primes p ≤ X, p ≠ 5, have p² ∤ F_(p − (p/5)). *Source:* `Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences`, project [05](projects/05-szpiro-fueter-polya-faltings-cosets/src/P/AbcPolynomialMethod/TowerConstants/AbcStatementTower.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=SzpiroConjecture.OverField#d=Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences)).
* [`ManyTermAbc`](further/statements/ManyTermAbc.lean). ManyTermAbcComputable, with explicit witness (n, d, t) ↦ kappa40 (…) n d t: for n ≥ 2, a number field K of degree d and x ∈ K^(n+1) with Σ xᵢ = 0 and NoVanishingSubsum x, affineHeight x ≤ (C(n, 2) + 1/(t + 1))·logRadical x + A(n, d, t)(1 + log |disc K|) with A computable. No exceptional set; `affineHeight x` here is the absolute logarithmic projective height of the whole tuple. *Source:* `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable`, project [11](projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceTheoremEstimates/CCComputable.lean) ([explore](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/explore.html?s=EffectiveSubspace#d=ExplicitBounds.SubspaceTheorem.manyTermAbc_computable)).

**The abc conjecture in its classical form**

* [`AbcConjecture`](further/statements/AbcConjecture.lean). For every ε > 0 there is K such that c ≤ K · rad(abc)^(1+ε) for all positive coprime integers a, b with a + b = c; the constant is not specified. The root file `Main.lean` of project 15 states it and proves it from the framework's `fullCardIdentity`. No proof file imports that file, and the statement follows from the published `AbcInequalityRationals`, which gives explicit constants. *Source:* `coprimeLeRadical`, project [15](projects/15-zilber-pink/src/Main.lean).

## The projects

The release is organised as 15 independent Lake projects, each with its own copy of the files it needs (a module of
the release that occurs in several projects is at the same path in each, but its text there need not be the same;
see [How this edition was made](#how-this-edition-was-made)). The directory names say what each project proves; the
second column is the release's own name for it.

| Project | In the release |
| --- | --- |
| [`01-torsion-lang-silverman-shafarevich`](projects/01-torsion-lang-silverman-shafarevich/) | `project-01` |
| [`02-sharp-mordell-faltings-bmy`](projects/02-sharp-mordell-faltings-bmy/) | `project-02` |
| [`03-effective-mordell-skolem-ridout`](projects/03-effective-mordell-skolem-ridout/) | `project-03` |
| [`04-bombieri-lang-heights-hypersurfaces`](projects/04-bombieri-lang-heights-hypersurfaces/) | `project-04` |
| [`05-szpiro-fueter-polya-faltings-cosets`](projects/05-szpiro-fueter-polya-faltings-cosets/) | `project-05` |
| [`06-vojta`](projects/06-vojta/) | `project-06` |
| [`07-polynomial-values`](projects/07-polynomial-values/) | `project-07` |
| [`08-uniform-mordell-count`](projects/08-uniform-mordell-count/) | `project-08` |
| [`09-bombieri-lang-heights-explicit`](projects/09-bombieri-lang-heights-explicit/) | `project-09` |
| [`10-szpiro-over-rationals`](projects/10-szpiro-over-rationals/) | `project-10` |
| [`11-abc-roth-subspace-class-groups`](projects/11-abc-roth-subspace-class-groups/) | `project-11` |
| [`12-four-term-equation`](projects/12-four-term-equation/) | `project-12` |
| [`13-abc-number-fields`](projects/13-abc-number-fields/) | `project-13` |
| [`14-l-function-zeros`](projects/14-l-function-zeros/) | `project-zeros` |
| [`15-zilber-pink`](projects/15-zilber-pink/) | `project-zilber-pink` |

Inside a project, `src/` has the library roots `Statements`, `P`, `Q` and `R` (the release compiles `P`, `Q` and
`R` with different options, so they stay separate). Under each root, files are grouped by their import structure:
`P/<Area>/<Group>/<File>.lean`, with at most 100 files in any directory. The 1,581 `P` modules that all 56 proofs
use are under `P/Framework/<Area>/<Group>/` (10 areas, 42 groups), and the 33 `Q` modules that all 56 proofs use
are in `Q/WittVectorsAndTensors/TensorValuationMetrics/`. Areas and groups are communities of the import graph
(files that import one another, are imported together, or import the same files), so many directories mix topics.
Their names were chosen by readers of the declarations they contain (951 directories are described in
[`names/directories.tsv`](names/directories.tsv)), and like the identifier names they are descriptive guesses, not
claims about the mathematics. Some files are named after their main declaration; the others keep the edition's
machine-made file names. 42 files were placed by hand.

## Building

Each project builds on its own. For example:

```sh
cd projects/11-abc-roth-subspace-class-groups
lake exe cache get                                   # Mathlib's prebuilt files
lake build +Statements.AbcInequalityRationalsProved  # one proof file and everything it imports
```

A full build of a project (its own files, with Mathlib from the cache) took between 14 and 51 minutes on a
192-core machine; expect it to take correspondingly longer on smaller machines.

`lake build` without a target builds the lakefile's default targets: in projects 01–13 the root files, which
import the proof files; in projects 14 and 15 every file, including the 137 library files that no proof file
imports.

## Verification

> **Draft of 18 December 2026, for review.** The names changed on 18 December (see
> [How this edition was made](#how-this-edition-was-made), step 5) have not yet been built and checked. What
> follows describes the verification of 17 December, of the tree before those changes; it will be repeated. The
> explorer's data and the outputs in [`tools/extras/`](tools/extras/) are also those of 17 December until then.

Every project was built from this repository's files, and every proof checked by several independent checkers:
con-leche and con-ron (each also comparing the proof against the published statement), nanoda, Lean's default and
paranoid kernels, and `lake comparator`, plus whole-closure replays by Lean's kernel and by lean4lean. All 448 checks
of the 59 target theorems and all 50 replays pass, and so do all 480 checks of the 60 standalone statements of
[further theorems](#further-theorems-in-the-source). Details, and the tree of each project that was checked:
[`VERIFICATION.md`](VERIFICATION.md); every log and export: <https://math.mit.edu/~drew/alpoge-anon-claude/>.

## The explorer

> **Draft of 18 December 2026, for review.** The data in [`explorer/`](explorer/) were extracted from the builds of
> 17 December and have not been extracted again for the names and file names changed on 18 December. A copy run
> from these files shows the names of 17 December, cannot load the Lean text of 576 files renamed since then, and
> in the other files changed since then places its links by the earlier text
> ([`tools/explorer/check_sources.py`](tools/explorer/check_sources.py) counts the 576 files, and 4,783 further
> files in which a link no longer lies within its line). The data will be extracted again from the builds of the
> repeated verification.

The explorer is online at <https://math.mit.edu/~drew/alpoge-anon-claude/explorer/>. To run a copy of your own:
[`explorer/`](explorer/) is a static web page. Its data were extracted from the builds of this repository's
projects; the Lean text itself is read from the files in `projects/`, so the page needs to reach them. Two ways:

* **With the repository.** Serve the repository root with any static web server, for example

  ```sh
  python3 -m http.server 8000   # from the repository root
  ```

  and open <http://localhost:8000/explorer/>.
* **On its own** (for example on GitHub Pages, whose sites are limited to about 1 GB, less than this repository):
  publish only `explorer/`, and point it at the repository's files by setting, in `explorer/explore.html`,

  ```html
  <meta name="source-base" content="https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/main/">
  ```

From the list of statements, open a proof to see everything it depends on: as one zoomable map of its files and
declarations, as nested dependency graphs below the theorem that proves the statement, or as an outline, with the
Lean text of each declaration, every identifier linked. Each declaration also shows its name in the release as
received and, if its name was chosen or confirmed individually, the description from
[`names/renames.tsv`](names/renames.tsv) and what the name is based on; files changed by the edits are marked. The [atlas](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/atlas.html) shows all the proofs at once: every file
that some proof imports on one map, coloured by how many of the 56 proofs use it (or by which of two chosen statements
do), with, for every file and declaration, the list of proofs that use it; each proof's view lists the same for any of
its declarations.

## How this edition was made

1. **Renaming.** The readable edition replaces 282,317 distinct coded identifier spellings and renames
   100,345 module paths ([`names/identifiers.tsv`](names/identifiers.tsv), [`names/scoped.tsv`](names/scoped.tsv),
   [`names/modules.tsv`](names/modules.tsv)). Reversing it reproduces all 100,481 archived Lean files byte for
   byte ([`tools/edition/rebuild.py`](tools/edition/rebuild.py)).
2. **Edits.** The edits were made on the release's own sources, with their coded names, and carried into the
   readable names by the same renaming ([`tools/make_tree.py`](tools/make_tree.py)).
3. **Layout.** [`tools/cluster_all.py`](tools/cluster_all.py) clusters the import graph of all projects together,
   and [`tools/relayout.py`](tools/relayout.py) moves the files and rewrites every `import` accordingly. This is the
   first layout ([`names/directory-layout.tsv`](names/directory-layout.tsv)); the tree of steps 1–3 was built
   and verified on 15 December, before the final names.
4. **Final names.** On top of the dictionary, 2,193 names were chosen deliberately on 16 December
   ([`names/renames.tsv`](names/renames.tsv)): counterparts of the published statements' own names, names chosen by
   readers of the Lean source (for the core vocabulary, the fields of the central structures, the namespaces and the
   declarations cited by the proof files), in two reviews and after a second reading of every description, names for
   the theorems listed under [Further theorems in the source](#further-theorems-in-the-source) and for what they
   state, and names carried over to declarations that have the same release word and, once every reference is
   resolved, the same statement, or that are parallel definitions. Words that the release left in plain text were
   never changed, and every name not in the table keeps the dictionary's word. The descriptions in `renames.tsv` are
   editorial summaries, written and checked against the source by Claude readers; they are not the authors', and the
   Lean text is the authority. No docstrings or comments were added to the Lean files.

   A release code does not have one meaning: the same word names unrelated things in different namespaces, and one
   qualified name can have different definitions in different projects. The common framework exists in two versions,
   one in projects 01–13 and one in project 14 (`14-l-function-zeros`); project 15 (`15-zilber-pink`) has the text of
   project 14, with the window definitions of projects 01–13 at top level and those of project 14 again inside the
   namespace `ArithmeticProofFramework.ZerosVariant`. So the names were applied per occurrence, from the positions
   that Lean records for every reference when it builds a project (its `.ilean` files), never by replacing a word
   everywhere ([`tools/final/`](tools/final/)). The files were then moved to their final paths
   ([`names/final-modules.tsv`](names/final-modules.tsv)): one path per release module, the same in every project
   that contains it, though not necessarily with the same text.

   Lean records references only for the files it builds, and 154 of the 100,481 files are not imported by any
   proof file ([`names/unimported-files.tsv`](names/unimported-files.tsv): the root files `Main.lean` and
   `Main2.lean`, and 137 library files of projects 14 and 15), so the first builds of the renamed tree did not
   include them. In those files the names were applied from the text alone, which left three lines to correct.
   The lakefiles of projects 14 and 15 list every file, and the verification runs of these two projects compile
   all of them (see [`VERIFICATION.md`](VERIFICATION.md#files-that-no-proof-file-imports)).

   [`tools/check_final.py`](tools/check_final.py) checks the result without building anything: it renders every
   released Lean file in the edition's words and the first layout (as [`tools/check_tree.py`](tools/check_tree.py)
   did for the first version of this repository), substitutes the 26 edited files ([`edits/base/`](edits/base/)),
   applies the recorded replacements ([`names/occurrences/`](names/occurrences/)) and compares the result with
   `projects/`. All 100,481 released Lean files are reproduced exactly. Apart from identifier spellings and module
   names, the final files differ from the edition's rendering only in the 12 [edits](edits/EDITS.md), in the
   indentation of a few continuation lines (Lean's layout rules), and in a space after `∂` before a name that begins
   with R or L (Mathlib has the notation tokens `∂R` and `∂L`).

   The final tree was then built and verified in full on 16 December.

5. **Inherited words.** The edition as first published (16 December) had a defect in its names. A dictionary
   word replaces its code wherever the code occurs, and 480 of the dictionary's words had been written for one
   identified declaration: a published definition or theorem, or a definition named in review. Every other
   declaration, field, local name and file with the same code carried that word too, whatever it was:
   `abc_and_logarithmicRadicalBound` was the abc theorem in one namespace and a ring of integers in ten others.
   Step 4 named declarations one at a time and did not look at where their dictionary words also sat. Only names
   were affected; they play no part in any check.

   On 17 December every declaration, namespace and structure field that carries such a word, or a machine-made
   word that names a published result and sits on two or more declarations, was read against the Lean source:
   2,290 items carrying 414 words. A first reader decided for each whether the word is true of it (it is the
   declaration the word was written for, a parallel copy of it, or an accurate description) and otherwise named
   it from what its code says; a second reader then checked every decision, name and description independently,
   changed 45 names and corrected 763 descriptions. 1,246 items were renamed and 1,044 kept their word, and the
   whole verification was repeated on that tree.

   On 18 December the review was extended to three things it had left unread:

   * **Machine-made names that mention a published result or one of the 480 words.** A program built these
     names from one declaration's signature or from the namespace it sits in: hundreds of declarations in the
     namespace `ArtinLSeries` were called `artinLSeries_N` whatever they are, and one of them is `⌈β₀ / η⌉`.
     The review of 17 December had read such a word only where it sat on two or more declarations. The 2,301
     names of this kind that remained (2,192 declarations, 84 structure fields and 25 namespaces) were read by
     a stricter rule: a name may mention a published result, a notion or one of the 480 words only if the item
     is about it, with that object in its statement; lying in a namespace, project or file called after the
     result is not enough. 1,350 were renamed and 951 kept. The 341 machine-made names that the review of
     17 December had kept were read again by the same rule, and 113 of them were renamed. A second reader
     checked all of these decisions, changed 211 names and corrected 513 descriptions.
   * **File names.** 165 files were still named with one of the words of the review of 17 December without
     being named after a declaration that carries it. Each was read by two readers: 135 were renamed after what
     they contain and 30 kept their name. That list had been drawn up before the machine-made names above were
     read, and it did not include files named with those words. An inventory of the finished tree found them: of
     the 286 file names that mention a published result or one of the 480 words, 39 had been read, 168 are the
     name of a declaration or namespace of the file whose name was itself read or chosen, and 79 had been read by
     no one, most of them named after a declaration that has since been renamed. These 79 were read in the same
     way, by the stricter rule: 54 were renamed and 25 kept their name. In all 244 file names were read: 189
     renamed, 55 kept.
   * **Files that no proof file imports.** Lean's records of the builds do not reach the 137 library files that
     no proof file imports ([`VERIFICATION.md`](VERIFICATION.md#files-that-no-proof-file-imports)), so their
     528 declarations had been in no list. Twelve of them, and two namespaces, have a name of the kind above.
     They were read, and five were renamed, among them `abcAndLogarithmicRadicalBoundIff_2`, now
     `exists_monoidHom_ker_le_pUnits`.

   After these passes the finished tree was searched once more for every name that mentions a published result
   or one of the 480 words and that no reader had judged. For declarations and namespaces it found three: names
   that a program had made by following a renamed declaration (below) and that still mentioned such a word
   afterwards. They were read by two readers; one was renamed and two kept. For file names it found the 79 above,
   and for local names the words described below.

   In these passes 4,594 items were read: 2,710 were renamed and 1,884 kept their name. Both are in
   [`names/renames.tsv`](names/renames.tsv) with their descriptions. With them:

   * 605 machine-made words that were built on a replaced word followed the new name of the declaration they
     refer to, where every declaration they depend on that carried the word received the same new name;
   * a word that names a local variable or a hypothesis in a proof says nothing about it: in about 21,000 places
     such uses now have a neutral machine-style word (`argumentInProof_130`), five section labels became
     `Auxiliary`, and one local notation was renamed. This holds for the reviewed words wherever they name a
     local, and for 194 words that the dictionary had written for local names only and that mention a published
     result or one of the 480 words (`hSiegelEqBy` on a hypothesis about a fixing subgroup, `hLogLeAbcStatement`
     on an identity between degrees); 17 numbered variants of `hNeInProof`, a word that says nothing of the
     kind, were left;
   * project 12 has 17 words of its own ([`names/scoped.tsv`](names/scoped.tsv)). They also sat on 17 declarations
     that project 12 shares with other projects and on local names; those are now spelled as in the other
     projects. One namespace was `FourTermSeventhPowers` in project 12 and `ChildParentTheory` in project 04; it
     is `ValuationComplexes` in both;
   * 752 files were renamed by these passes: the 189 above, and the others because they were named after a
     declaration that was renamed; the directories are unchanged;
   * eight of the standalone statements in [`further/`](further/) copy a definition that was renamed in the
     source (`evalVec`), a ninth copies a local name that was replaced, and two bridges refer to a namespace that
     was renamed; the copies and their bridges follow.

   **A third reading.** After these passes an independent review read the names of the edition against the
   declarations they stand on, whether or not they mention a published result, and listed 1,347 that it found
   false or misleading: 700 on declarations, structure fields and namespaces, 87 on files and 560 on local names.
   It showed two things the passes above had missed. Their rule asked whether an item is *about* what its name
   mentions, not whether the whole name is true of it: `dedekindZetaEqZero` had been kept because its theorem is
   about the Dedekind zeta function, and the theorem says that the function is real on the real axis, not that it
   is zero (it is now `dedekindZeta_ofReal_im`). And most of the findings on declarations, 407 of 683, were on
   dictionary words that no reader had seen, because they mention no published result:
   `derivIdealSheafIterate_pow_le` was the name of 32 lemmas and is true of one of them; another is
   `(a + 1)^(r+1) ≤ a^(r+1) + (r + 1)(a + 1)^r` for real `a ≥ 0`.

   The findings were taken as proposals and read like the earlier lists, each by a first reader and by an
   independent second one, against the Lean source:

   * **Declarations, fields and namespaces.** The 700 findings are 683 items once copies in several projects are
     joined. 524 were renamed, 307 of them with the name the review proposed and 217 with another, and 159 kept
     their name: most of these are plain or vague but true (the `abcStatement…` lemmas are about the height
     `ht` of the source's namespace `AbcStatement`), some are the authors' published spellings, and in a few
     the review had misread the code (`valueEqZero_649` does conclude `= 0`).
   * **What followed from them.** A word that is false of one declaration is usually false of the others that
     carry it, and they are other statements, not copies. The readers named, and a text comparison found,
     declarations outside the list that have the text of a renamed item, carry the same false word in the same
     development, or are named after a definition that was renamed; these were read in the same way, and then
     the names that followed from those: 228 items in all. 202 of them had a name that is false or misleading;
     200 were renamed, and two are theorems of a file under `src/Statements/`, where this review changes no
     name: they keep their word, `rootIff_3`. The 25 declarations
     called `subgroupEquivEval` now have 23 different names, and 18 of the 19 called `PostCarrier` have 17.
   * **Names cited in this repository's documents.** Every declaration that the README and
     [`further/`](further/) cite by name had been read. The edited theorems that
     [`edits/EDITS.md`](edits/EDITS.md) describes had not: `dualNumber_17` is a lower bound for the norm of a
     theta series, and no dual number occurs in it (now `sub_le_thetaSeries_norm_sq`). These 23 declarations
     and 10 that their reader named were read: 24 renamed, 9 kept. The 24 helper lemmas that the edits added
     beside a theorem (`…_gen`, `…_e1`) are spelled as their theorem with a suffix, and the 20 whose theorem
     was renamed follow it.
   * **File names.** Of the 87 findings, 37 files had moved with a declaration that was renamed, 12 are named
     after a declaration that was read and kept, and 38 were read by two readers: all 38 were renamed.
     Another 25 files were on no list: each was still named after a declaration of its own that this reading
     renamed. They were read in the same way: 24 renamed, 1 kept. So 63 file names were read here, and the
     second readers changed two of them.
   * **Local names.** The findings are 50 words: 43 that state a relation which the hypothesis they name does
     not have (`rEqZero` on a hypothesis that something is not zero), `hMap` and six others. The dictionary
     gave one word to every local name with the same code, so no word can be true of all of them, and a
     neutral one was chosen, as above, in about 45,000 places; 15 findings were on names that are already
     neutral. Another 81 words that this reading replaced on a declaration, a field or a namespace also name
     locals, in about 51,000 places, where the dictionary's word had stayed; they were made neutral in the same
     way.
   * **Section labels.** A `section` label has the code of some declaration and so the dictionary's word for it.
     31 of the words that this reading replaced also label sections. For 29 of them, replaced on at least four
     in five of the declarations that carry them and were read, the label became `Auxiliary`, as in December
     (550 sections): a label that followed one declaration's new name would stand over sections that have
     nothing to do with it. `PlaceImpl` and `pts`, kept on most of their declarations, remain.
   * **The heights of the subspace theorem.** Six findings concern names of the published statement
     [`EffectiveSubspace`](statements/EffectiveSubspace.lean), which are the authors' and are kept: there
     `relativeLogHeight x` is the product of the local sup norms of `x`, with no logarithm, and
     `affineHeight x` is its logarithm divided by `[K : ℚ]`, the absolute logarithmic height of `x` as a
     projective point (it does not change when `x` is scaled, and is 0 for the single coordinate 2 over ℚ);
     the height of an affine point is `formHeight`, which adjoins a coordinate 1. The internal declarations
     of the same names follow the published spelling.

   In all the third reading read 944 declarations, fields and namespaces: 748 are renamed and 196 keep their
   name. 714 of them were read for the first time (663 dictionary words, and 51 names that had only followed a
   rule), and of the 230 that a reader had judged before, 84 were renamed: 55 that had been kept, and 29 that
   had been given a name. The second readers changed 37 names and corrected 178 descriptions, and nine names
   were settled after the two readings: five because a definition they are built on was renamed later in the
   same pass, and the two theorems under `src/Statements/` above ([`tools/inherited-words/third-pass.tsv`](tools/inherited-words/third-pass.tsv) has every
   decision with the review's proposal, both readings and the reason).

   With the third reading, 891 files are renamed in all ([`names/final-modules.tsv`](names/final-modules.tsv)),
   155 of them by it: the 62 above and 93 that are named after a declaration it renamed. 35 of the 605 names
   that had followed a renamed declaration were read in it and have a decision of their own. The names that the
   README, [`further/`](further/) (15 statements, 24 bridges, 5 bridges to Formal Conjectures and the table),
   five challenge files in [`tools/extras/`](tools/extras/) and [`edits/EDITS.md`](edits/EDITS.md) cite were
   changed with the source: 15 of the 60 further theorems lie in five namespaces that were renamed
   (`NatCastFloorEqFloorLeFloorTheory`, for one, is now `ExplicitConsequences`).

   The names were applied as in step 4, per occurrence and from the tree before the final names
   ([`tools/inherited-words/`](tools/inherited-words/README.md)), and
   [`tools/check_final.py`](tools/check_final.py) again reproduces all 100,481 files from the release and the
   tables: 372,719 lines in 50,773 files differ from the edition of 16 December, in names only
   ([`tools/inherited-words/shape.py`](tools/inherited-words/shape.py)): in every changed line the text around the
   identifiers and module names is the same byte for byte, comments, strings and numbers included, with three
   exceptions. Four lines declare the one renamed local notation, whose name is the string of its declaration.
   Two continuation lines stand further right, each with the tactic block that it continues, because a
   name before that block grew (Lean reads a tactic block by its column), and one line of a file that three
   projects have stands two columns further left, because the name before its block got shorter. And in 21 comment lines of 12 files,
   all of them comments that the [edits](edits/EDITS.md) wrote, a theorem that was renamed is cited by its new
   name. In the library files that no proof file imports the names are applied from the text alone (step 4),
   and where several declarations carry one word the declaration that an occurrence refers to is guessed.
   Compiling those files found 15 lines, in four files of project 15, where the guess was wrong; they are
   corrected ([`tools/inherited-words/unbuilt-guesses.tsv`](tools/inherited-words/unbuilt-guesses.tsv)). **Draft of 18 December: the verification has not yet been repeated on these files. The results
   reported under [Verification](#verification) are those of 17 December, for the tree before the changes of
   18 December.**

   What these readings did not cover. Most names of the edition are still the dictionary's: one word for each
   code, inferred from the signature or the role of one declaration, and read against no declaration. The third
   reading is the only measure there is of how good those words are, and it is not a reassuring one: of the 228
   declarations that it read only because they share a word or a text with an item of the review, 202 had a
   name that is false or misleading. 5,194 declarations still carry, as their own name, one of the words that
   this reading replaced on another declaration (`ackMembership` on 310 of them), and no one has read them. Local
   names are the dictionary's throughout, apart from those made neutral above, and so are the file names that no
   reading listed. A name that has no row in [`names/renames.tsv`](names/renames.tsv) is a label and not a
   description; the Lean text is the authority. Also not covered: 148 machine-made names inside the proof files,
   which name the equalities between published and internal definitions (`bogomolovMiyaokaYauEqArithmetic_16`),
   and the other declarations of the 137 library files that no proof file imports.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)); see [`NOTICE`](NOTICE) for copyright.
