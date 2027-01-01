module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Coefficient
import Mathlib.Tactic.Positivity

/-! The input-side cost of a measured real assembly fits the complex registration budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Atlas Pressure.Geometry Finset Real
open scoped Classical
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {u : Finset (Object (Cell (n*b)))} {C c B R : ℝ}

open Acceleration.Scalar

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem registration (hu : u ∈ source n b A ha) (hc : 0 < c)
    (hC : 0 ≤ C) (hb : 1 ≤ B) (hr : 0 ≤ R) (D : ℝ)
    (L : ContinuousMultilinearMap ℝ (fun _ : u => E) F)
    (hl : ‖L‖ ≤ B * ((∏ i : u, R * exp (C*(regionOf i.val).card)) * 2^Fintype.card ↥u)) :
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : u => Hull E) (Hull F),
      ‖f‖ ≤ share C D u * multiplier D (c*B*R*2) ^ u.card ∧
      ∀ x : ↥u → E, f (fun i => embed E (c⁻¹ • x i)) = embed F (L x) := by
  obtain ⟨f,hf,he⟩ := normalize L hc
  refine ⟨f,hf.trans ?_,he⟩
  have hn := (mem_filter.mp hu).2.1
  have hb' := zero_le_one.trans hb
  rw [Fintype.card_coe,prod_coe_sort u (fun i => R * exp (C*(regionOf i).card))] at hl
  rw [Fintype.card_coe]
  refine le_trans ?_ (payment hu hC (show 0 ≤ c*B*R*2 by positivity) D)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hl (pow_nonneg hc.le _)).trans
      (coefficient u hn hc.le hb hr (fun i => exp (C*(regionOf i).card))
        (fun _ => (exp_pos _).le))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
