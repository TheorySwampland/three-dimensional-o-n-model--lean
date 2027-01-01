module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Curve

/-! Read a jet against the true constant row and every signed row of the same degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

def weighted (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (g : Word A s → Direction) : Direction :=
  ∑ z, value R F z * g z

theorem weighted_zero (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (g : Word A s → Direction) :
    coeff 0 (weighted R F g) = R (fun z => coeff 0 (g z)) := by
  rw [coeff_zero_eq_constantCoeff_apply,weighted,map_sum]
  simp only [map_mul,value_base,coeff_zero_eq_constantCoeff_apply]
  exact rowExpansion R (fun z => constantCoeff (g z))

theorem weighted_real (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (g : Test A s) (n : ℕ) :
    coeff (n+1) (weighted R F (fun z => C (g z))) = F n g := by
  simp only [weighted,map_sum,coeff_mul_C,value_succ]
  exact rowExpansion _ _

theorem weighted_terms (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (g : Word A s → Direction) (d : ℕ) :
    coeff d (weighted R F g) =
      ∑ j ∈ range (d+1), coeff (d-j) (weighted R F (fun z => C (coeff j (g z)))) := by
  rw [weighted,map_sum]
  simp_rw [mul_comm (value R F _)]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [weighted,map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [coeff_mul_C,mul_comm]

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
