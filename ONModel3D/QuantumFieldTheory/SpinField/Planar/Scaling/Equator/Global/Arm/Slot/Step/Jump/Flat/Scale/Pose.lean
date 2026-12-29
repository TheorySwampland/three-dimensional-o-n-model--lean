module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Inclusion
import Mathlib.Tactic.Linarith

/-! The narrow angular difference is paid by two readings in the
fixed-angle range. The first hinge and its moving endpoint are shifted
together to keep the observation site fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

theorem sandwich (hs : StripEntropy S M) (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (ht : t ∈ Icc (1/10:ℝ) (1/5)) (hN : 4*A ≤ N*sin b) (l : ℝ) :
    0 ≤ H S b A N b l - H S b (2*A) N b l ∧
    H S b A N b l - H S b (2*A) N b l ≤
      H S b (b*A) (N+A/2) t (l+A/2) - H S b (4*A) N t l := by
  have ht₀ : b ∈ Icc b (1/5) := ⟨le_rfl,by linarith only [hb.2]⟩
  have ht₁ : t ∈ Icc b (1/5) := ⟨by linarith only [ht.1,hb.2],ht.2⟩
  have hp := sin_pos_of_pos_of_lt_pi hb.1 (by linarith only [hb.2,pi_gt_three])
  have hr : b*A ≤ (N+A/2)*sin b := by
    linarith only [hN,mul_le_mul_of_nonneg_right hb.2 hA.le,hA,mul_pos hA hp]
  rw [read_eq S hb ht₀ hA (by linarith only [hN,hA]),
    read_eq S hb ht₀ (by positivity : 0 < 2*A) (by linarith only [hN,hA]),
    read_eq S hb ht₁ (mul_pos hb.1 hA) hr,
    read_eq S hb ht₁ (by positivity : 0 < 4*A) hN]
  constructor
  · refine sub_nonneg.mpr (inside_antitone hs.submod hs.site (measurable_chart ..)
      (measurable_chart ..) (fun z hz => ⟨?_,hz.2⟩) _)
    have hm := hz.1
    rw [sub_self,cos_zero] at hm ⊢
    linarith only [hm,hA]
  apply sub_le_sub _ (inside_antitone hs.submod hs.site
    (measurable_chart ..) (measurable_chart ..) (large_subset hA hb ht) _)
  let d : ℂ := -↑(A/2:ℝ)
  have hd : MeasurableSet ((fun z => z + d) ⁻¹' chart b N b A) :=
    (measurable_chart ..).preimage (measurable_id'.add_const d)
  have hh := inside_translate S d (A := (fun z => z + d) ⁻¹' chart b N b A)
    (B := chart b N b A) (fun _ => Iff.rfl) ((l+A/2:ℝ):ℂ)
  rw [Complex.ofReal_add,show (↑l + ↑(A/2:ℝ)) + d = (l:ℂ) by unfold d; rw [add_neg_cancel_right]] at hh
  rw [Complex.ofReal_add]
  exact hh.le.trans (inside_antitone hs.submod hs.site (measurable_chart ..)
    hd (small_subset hA hb ht) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end
