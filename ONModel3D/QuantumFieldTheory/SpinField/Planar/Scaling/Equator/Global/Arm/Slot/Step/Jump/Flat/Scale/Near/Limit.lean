module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Definition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Remove the lower cut at a fixed upper height. Each positive
slope leaves a finite ray, so the one-site bound suffices on this interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

theorem body_iff (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2)) (H : ℝ) (z : ℂ) :
    z ∈ Pose.body b (H / sin b) b A ↔
    (z.im < 0 ∧ -A < z.re) ∨ (0 < z.im ∧ z.im < H ∧ Path.straight b z.im < z.re) := by
  have hs := acute_sine hb
  have hc := acute_cosine hb
  have hu : z.im < z.re * tan b ↔ Path.straight b z.im < z.re := by
    rw [Path.straight,tan_eq_sin_div_cos,cot_eq_cos_div_sin,
      ← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hc,div_lt_iff₀ hs]
  simp only [Pose.body,mem_ofPred_eq,sub_self,tan_zero,cos_zero,sin_zero,
    mul_zero,zero_mul,sub_zero,mul_one,div_mul_cancel₀ _ hs.ne',hu]
  constructor
  · rintro ⟨hx,h|⟨hf,hh⟩,hn⟩
    · exact .inl ⟨h,hx⟩
    rcases lt_or_gt_of_ne hn with h|h
    · exact .inl ⟨h,hx⟩
    exact .inr ⟨h,hh,hf⟩
  rintro (⟨h,hx⟩|⟨h,hh,hf⟩)
  · exact ⟨hx,.inl h,h.ne⟩
  have hp : 0 < Path.straight b z.im := by
    rw [Path.straight,cot_eq_cos_div_sin]
    exact mul_pos h (div_pos hc hs)
  exact ⟨(neg_lt_zero.mpr ha).trans (hp.trans hf),.inr ⟨hf,hh⟩,h.ne'⟩

theorem tendsto_read (hs : StripEntropy S M) (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2))
    (H l : ℝ) :
    Tendsto (fun T => read S T H A b l) atTop (𝓝 (Pose.H S b A (H/sin b) b l)) := by
  refine tendsto_inside hs.submod hs.site (K := fun T => J T H 0 A (Path.straight b))
    (fun T => measurable_J T H 0 A (profile H b).1) (.of_forall fun T z hz => ?_) ?_ _
  · rw [body_iff ha hb]
    rcases hz with h|h
    · exact .inl ⟨h.2.1,by simpa only [zero_mul,sub_zero] using h.2.2⟩
    exact .inr h
  intro z hz
  rw [body_iff ha hb] at hz
  filter_upwards [eventually_gt_atTop (-z.im)] with T hT
  rcases hz with h|h
  · exact .inl ⟨by linarith only [hT],h.1,by simpa only [zero_mul,sub_zero] using h.2⟩
  exact .inr h

theorem limit_disk (hs : StripEntropy S M) (he : ExteriorDecay S)
    (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2)) (hl : l ∈ Ioo 0 (H/sin b)) :
    |Pose.H S b A (H/sin b) b l| ≤ Erase.B S (min l (H/sin b-l)/2) := by
  apply le_of_tendsto (tendsto_read hs ha hb H l).abs
  filter_upwards [eventually_ge_atTop (H/sin b)] with T hT
  have h := disk hs he ha hb hl hT
  rwa [div_mul_cancel₀ _ (acute_sine hb).ne'] at h

theorem limit_nonneg (hs : StripEntropy S M) (ha : 0 < A)
    (hb : b ∈ Ioo 0 (π/2)) (H l : ℝ) :
    0 ≤ Pose.H S b A (H/sin b) b l - Pose.H S b (2*A) (H/sin b) b l := by
  have h := tendsto_read hs (mul_pos two_pos ha) hb H l
  exact sub_nonneg.mpr (le_of_tendsto_of_tendsto h (tendsto_read hs ha hb H l)
    (.of_forall fun _ => read_mono hs (by linarith only [ha]) _ _ _ _))

theorem limit_flux (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hb : b ∈ Ioo 0 (π/2)) :
    sin b * (∫ l in Ioo 0 (H/sin b), Pose.H S b A (H/sin b) b l -
      Pose.H S b (2*A) (H/sin b) b l) ≤ stripGap S A + Force.F S A H (A/4) := by
  have ht :
      Tendsto (fun T => ∫ l in Ioo 0 (H/sin b), read S T H A b l - read S T H (2*A) b l)
        atTop (𝓝 (∫ l in Ioo 0 (H/sin b), Pose.H S b A (H/sin b) b l -
          Pose.H S b (2*A) (H/sin b) b l)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M+M)
      (.of_forall fun T => ((measurable_read S T H A b).sub
        (measurable_read S T H (2*A) b)).aestronglyMeasurable)
      (.of_forall fun T => .of_forall fun l => ?_)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (.of_forall fun l => (tendsto_read hs ha hb H l).sub
        (tendsto_read hs (mul_pos two_pos ha) hb H l))
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (inside_bound hs.site _ _) (inside_bound hs.site _ _))
  apply le_of_tendsto (ht.const_mul (sin b))
  filter_upwards [eventually_ge_atTop A] with T hT
  exact flux hs hf he hK hh ha hT hH hb _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
