module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Outside

/-! Decompose a reading into real tests without changing the finite marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)

theorem reading_terms {Ω : Type} [Fintype Ω] (p : Law Ω) (U g : Ω → Direction) (d : ℕ) :
    coeff d (reading p U g) = ∑ j ∈ range (d+1),
      coeff (d-j) (reading p U (fun x => C (coeff j (g x)))) := by
  rw [reading,average,map_sum]
  have h (x : Ω) : coeff d (C (p.mass x) * (U x * g x)) =
      ∑ j ∈ range (d+1), p.mass x * coeff j (g x) * coeff (d-j) (U x) := by
    rw [coeff_C_mul,mul_comm (U x),coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (coefficient_read _ _ (fun x => coeff j (g x)) _).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
