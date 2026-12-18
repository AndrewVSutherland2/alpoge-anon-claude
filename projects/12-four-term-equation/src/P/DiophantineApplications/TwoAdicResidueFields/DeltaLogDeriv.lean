import P.DiophantineApplications.TwoAdicResidueFields.Spec

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
open Classical Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def deltaLogDeriv (i : Fin 4) : F := δ (a i) / a i
def matrixIdentity_10 (i : Fin 4) : F := D (a i) / a i
def singleIdentity_5 (i j k l : Fin 4) : F :=
  (deltaLogDeriv δ a i - deltaLogDeriv δ a j) * (matrixIdentity_10 D a k - matrixIdentity_10 D a l) - (deltaLogDeriv δ a k - deltaLogDeriv δ a l) * (matrixIdentity_10 D a i - matrixIdentity_10 D a j)
def scaledDifferentialMinor (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![singleIdentity_5 D δ a 2 3 1 3, singleIdentity_5 D δ a 2 3 0 3, singleIdentity_5 D δ a 0 1 1 3, singleIdentity_5 D δ a 0 2 1 2] i)
def prodMemF : F := 4 * (a 0 ^ 8 * deltaLogDeriv δ a 0 + a 3 ^ 8 * deltaLogDeriv δ a 3 - a 1 ^ 8 * deltaLogDeriv δ a 1 - a 2 ^ 8 * deltaLogDeriv δ a 2)
end defs

end Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
