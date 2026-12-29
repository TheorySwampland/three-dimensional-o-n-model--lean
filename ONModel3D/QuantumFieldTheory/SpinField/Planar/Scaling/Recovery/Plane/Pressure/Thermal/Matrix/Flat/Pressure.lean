module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Flat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparable rectangular sheets share the same sublinear bound
on the deviation from the total volume pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Recovery.Plane.Pressure (critical)

variable {I : Type} [Fintype I]

theorem card_cells (D : Shape I) : Fintype.card (Cell D) = ∑ i, (D i 0).val * (D i 1).val := by
  rw [← Fintype.card_congr (sheetEquiv D),Fintype.card_sigma]
  simp only [Fintype.card_prod,ZMod.card]

/-- Along the even widths the error is bounded by the number of sheets
times a common arbitrarily small linear error. -/
theorem flat_pressure_bound [DecidableEq I] {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (D : Shape I) (L : ℕ+),
      R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
      |(network L ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)).value Finset.univ -
        (Fintype.card (Cell D) : ℝ)*L.val*Flat.pressure| ≤
        (Fintype.card I : ℝ)*ε*R.val := by
  filter_upwards [Flat.log_upper betaChi_pos.le critical hε hC] with R hR D L hL hL' hD hD'
  let A (i : I) : ℝ := (L.val : ℝ)*(D i 0).val*(D i 1).val*Flat.pressure
  have hA : (Fintype.card (Cell D) : ℝ)*L.val*Flat.pressure = ∑ i, A i := by
    rw [card_cells,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A,Nat.cast_mul]
    ring
  rw [flat_value_eq,hA,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, ε*R.val := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hl := Flat.log_lower betaChi_pos.le critical L (D i 0) (D i 1)
      have hu := hR L (D i 0) (D i 1) hL (hD i 0) (hD i 1) hL' (hD' i 0) (hD' i 1)
      change A i ≤ Real.log (Flat.full betaChi L (D i 0) (D i 1)) at hl
      change Real.log (Flat.full betaChi L (D i 0) (D i 1)) ≤ A i+ε*R.val at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith only [hu]
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix
end
