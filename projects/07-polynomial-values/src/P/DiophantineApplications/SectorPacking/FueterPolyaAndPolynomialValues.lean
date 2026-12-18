import P.DiophantineApplications.BinaryPolynomialValues.BinaryPolynomialValues
import P.DiophantineApplications.SectorPacking.Range

namespace Arithmetic.Deduction.BinaryValues

theorem notOntoNat : NotOntoNat := (binary_polynomial_values arithmeticEqMvPolynomial rangeInProof_3).1

theorem fewIfBelow : FewIfBelow := (binary_polynomial_values arithmeticEqMvPolynomial rangeInProof_3).2.1

theorem pairingUnique : PairingUnique := (binary_polynomial_values arithmeticEqMvPolynomial rangeInProof_3).2.2.1

theorem noIntPairing : NoIntPairing := (binary_polynomial_values arithmeticEqMvPolynomial rangeInProof_3).2.2.2

end Arithmetic.Deduction.BinaryValues
