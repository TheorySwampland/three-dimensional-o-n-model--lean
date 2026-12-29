module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Bound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! On every interval with a strictly positive lower angle the
terminal lengths are uniformly bounded. First integrate along the ray,
then let the lower wall recede in the angular integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

variable {p q : ℝ}

def row (S : Finset Sweep.Site → ℝ) (H A b : ℝ) :=
  ∫ l in Ioo 0 (H/sin b), l * (Pose.H S b A (H/sin b) b l -
    Pose.H S b (2*A) (H/sin b) b l)

def truncated (S : Finset Sweep.Site → ℝ) (T H A b : ℝ) :=
  ∫ l in Ioo 0 (H/sin b), l * (read S T H A b l - read S T H (2*A) b l)

theorem row_nonneg (hs : StripEntropy S M) (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2)) (H : ℝ) :
    0 ≤ row S H A b :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact mul_nonneg hl.1.le (limit_nonneg hs ha hb H l))

private theorem bound_at (hs : SiteBound S M) {L : ℝ} (hl : l ∈ Ioo 0 L) (T H A b : ℝ) :
    ‖l * (read S T H A b l - read S T H (2*A) b l)‖ ≤ L * (M+M) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hl.1]
  refine mul_le_mul hl.2.le ?_ (abs_nonneg _) (hl.1.trans hl.2).le
  exact (abs_sub _ _).trans (add_le_add (inside_bound hs _ _) (inside_bound hs _ _))

theorem tendsto_row (hs : StripEntropy S M) (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2)) (H : ℝ) :
    Tendsto (fun T => truncated S T H A b) atTop (𝓝 (row S H A b)) := by
  have hi (T : ℝ) := weight le_rfl
    (show IntegrableOn (fun l => read S T H A b l - read S T H (2*A) b l)
      (Ioo 0 (H/sin b)) from
        (integrable_read hs.site _ _ _ _ _ _).sub (integrable_read hs.site _ _ _ _ _ _))
  refine tendsto_integral_filter_of_norm_le_const
    (.of_forall fun T => (hi T).aestronglyMeasurable)
    ⟨(H/sin b)*(M+M),.of_forall fun T => ?_⟩ (.of_forall fun l => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact bound_at hs.site hl T H A b
  exact ((tendsto_read hs ha hb H l).sub (tendsto_read hs (mul_pos two_pos ha) hb H l)).const_mul l

theorem truncated_le (hs : SiteBound S M) (hH : 0 < H)
    (hp : 0 < p) (hb : b ∈ Ioo p (π/2)) (T A : ℝ) :
    ‖truncated S T H A b‖ ≤ H/sin p * (M+M) * (H/sin p) := by
  have hu : p ∈ Ioo 0 (π/2) := ⟨hp,hb.1.trans hb.2⟩
  have hv : b ∈ Ioo 0 (π/2) := ⟨hp.trans hb.1,hb.2⟩
  have hn := div_pos hH (acute_sine hv)
  have hl : H/sin b ≤ H/sin p := by
    apply div_le_div_of_nonneg_left hH.le (acute_sine hu)
    exact monotoneOn_sin ⟨((neg_lt_zero.mpr pi_div_two_pos).trans hu.1).le,hu.2.le⟩
      ⟨((neg_lt_zero.mpr pi_div_two_pos).trans hv.1).le,hv.2.le⟩ hb.1.le
  have hm : 0 ≤ M := (abs_nonneg _).trans (inside_bound hs ∅ 0)
  unfold truncated
  refine (norm_integral_le_of_norm_le_const (C := H/sin p * (M+M)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hi
    exact bound_at hs ⟨hi.1,hi.2.trans_le hl⟩ T H A b
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,max_eq_left hn.le]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg (hn.le.trans hl) (add_nonneg hm hm))

theorem row_limit (hs : StripEntropy S M) (ha : 0 < A) (hH : 0 < H)
    (hp : 0 < p) (hq : q ≤ π/2) (hm : ∀ T, Measurable (truncated S T H A)) :
    IntegrableOn (row S H A) (Ioo p q) ∧
      Tendsto (fun T => ∫ b in Ioo p q, truncated S T H A b)
        atTop (𝓝 (∫ b in Ioo p q, row S H A b)) := by
  have hb : ∀ T, ∀ᵐ b ∂volume.restrict (Ioo p q),
      ‖truncated S T H A b‖ ≤ H/sin p * (M+M) * (H/sin p) := by
    intro T
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b h
    exact truncated_le hs.site hH hp ⟨h.1,h.2.trans_le hq⟩ T A
  have ht : ∀ᵐ b ∂volume.restrict (Ioo p q), Tendsto (fun T => truncated S T H A b) atTop
      (𝓝 (row S H A b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b h
    exact tendsto_row hs ha ⟨hp.trans h.1,h.2.trans_le hq⟩ H
  have hmeas (T : ℝ) : AEStronglyMeasurable (truncated S T H A)
      (volume.restrict (Ioo p q)) := (hm T).aestronglyMeasurable
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht)
    (H/sin p * (M+M) * (H/sin p)) ?_,
    tendsto_integral_filter_of_norm_le_const (.of_forall hmeas)
      ⟨_,.of_forall hb⟩ ht⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ht] with b h ht'
  apply le_of_tendsto ht'.norm
  exact .of_forall fun T => truncated_le hs.site hH hp ⟨h.1,h.2.trans_le hq⟩ T A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
