module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Share
import Mathlib.Tactic.Positivity

/-! The price includes the factor for complexification of every input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

variable {C D R : ℝ} {k : ℕ}

theorem payment (hu : u ∈ source n b A ha) (hc : 0 ≤ C) (hr : 0 ≤ R) (D : ℝ) :
    2^u.card * (∏ i ∈ u, R * exp (C*(regionOf i).card)) ≤
      share C D u * multiplier D R ^ u.card := by
  rw [← exact_share]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) ?_) (by positivity)
  intro i hi
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_le.mpr (per_atom hu hi)) (Nat.cast_nonneg _) (by positivity))) hr

theorem payment_subtype (hu : u ∈ source n b A ha) (hc : 0 ≤ C) (hr : 0 ≤ R) (D : ℝ) :
    2^(Fintype.card ↥u) * (∏ i : u, R * exp (C*(regionOf i.val).card)) ≤
      share C D u * multiplier D R ^ u.card := by
  rw [Fintype.card_coe,prod_coe_sort u (fun i => R * exp (C*(regionOf i).card))]
  exact payment hu hc hr D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
