module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Envelope
import Mathlib.Topology.Order.IntermediateValue

/-! The length of the maximizing mean in continuity/sphere.md (2).
A bounded perturbation leaves a slope deficit of at most a constant
divided by the positive field. The intermediate value theorem then
gives the half-open interval in (4), with the endpoint supplied separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set Filter Topology

def lengthCurve (b : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (b^2 + (deriv φ x)^2)

theorem continuousOn_lengthCurve (b : ℝ) {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Ioi 0) φ)
    (hs : ConcaveOn ℝ (Ioi 0) (fun t => φ (Real.sqrt t))) :
    ContinuousOn (lengthCurve b φ) (Ioi 0) :=
  (continuousOn_const.add ((continuousOn_deriv_envelope hc hs).pow 2)).sqrt

theorem tendsto_lengthCurve {b m c C : ℝ} {φ : ℝ → ℝ} (hb : 0 ≤ b) (hm : b ≤ m)
    (ha : ∀ x, 0 < x → deriv φ x ∈ Icc 0 (Real.sqrt (m^2 - b^2)))
    (hF : ∀ x, 0 < x → x * Real.sqrt (m^2 - b^2) + c ≤ x * deriv φ x + C) :
    Tendsto (lengthCurve b φ) atTop (𝓝 m) := by
  have he : Tendsto (fun x : ℝ => (C-c)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := he.const_sub (Real.sqrt (m^2 - b^2))
  rw [sub_zero] at hl
  have hd : Tendsto (deriv φ) atTop (𝓝 (Real.sqrt (m^2 - b^2))) := by
    refine hl.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [sub_le_comm,le_div_iff₀ hx]
      linarith only [hF x hx]
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (ha x hx).2
  have ht := ((hd.pow 2).const_add (b^2)).sqrt
  rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hb hm 2)),
    add_sub_cancel,Real.sqrt_sq (hb.trans hm)] at ht
  exact ht

theorem Ico_subset_image_Ioi {f : ℝ → ℝ} {m x : ℝ} (hf : ContinuousOn f (Ioi 0))
    (ht : Tendsto f atTop (𝓝 m)) (hx : 0 < x) :
    Ico (f x) m ⊆ f '' Ioi 0 :=
  isPreconnected_Ioi.intermediate_value_Ico hx (le_principal_iff.mpr (Ioi_mem_atTop 0)) hf ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
