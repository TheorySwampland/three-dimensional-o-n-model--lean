module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted.Test

/-! Weighted straight charge bounds all uniformly bounded angular
tests. In particular the remote and near readings are admissible at
the same time and have nonnegative averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Signal

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {S : Finset Sweep.Site → ℝ} {M B α t β : ℝ} {f : ℝ → ℝ}

theorem weighted (hs : StripEntropy S M) (hr : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hf : Measurable f)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |f θ| ≤ B) : Weighted α (signal S f) t := by
  have hm : Measurable (signal S f) :=
    Profile.measurable hs (f := fun _ => f) (hf.comp measurable_snd) measurable_id
  unfold Weighted at hy ⊢
  refine (hy.const_mul B).mono' ((measurable_kernel α).mul
    (hm.comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (timeKernel_nonneg ha u),mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (Profile.upper hs hr hf hb _) (timeKernel_nonneg ha u)

theorem weighted_far (hs : StripEntropy S M) (hr : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hβ : β ∈ Ioc (0:ℝ) 1) :
    Weighted α (signal S (far β)) t :=
  weighted hs hr ha hy (far_measurable measurable_const measurable_id) (fun _ h => far_bound hβ h)

theorem weighted_near (hs : StripEntropy S M) (hr : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hβ : β ∈ Ioc (0:ℝ) 1) :
    Weighted α (signal S (near β)) t :=
  weighted hs hr ha hy (near_measurable measurable_const measurable_id) (fun _ h => near_bound hβ h)

theorem nonneg_far (hs : StripEntropy S M) (hβ : β ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    0 ≤ signal S (far β) t := by
  refine Profile.nonneg hs (fun θ hθ => ?_) t
  unfold far
  split
  · exact div_nonneg hβ.1.le hθ.1.le
  exact le_rfl

theorem nonneg_near (hs : StripEntropy S M) (_hβ : β ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    0 ≤ signal S (near β) t := by
  refine Profile.nonneg hs (fun θ hθ => ?_) t
  unfold near
  split
  · exact rpow_nonneg hθ.1.le _
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Signal
end
