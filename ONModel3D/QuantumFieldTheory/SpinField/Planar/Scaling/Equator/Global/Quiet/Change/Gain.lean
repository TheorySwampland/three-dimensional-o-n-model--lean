module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only increasing part of a two-ended change is the gain
on the concave wing. Its integrated price is the change of force. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop
open Time.Fixed
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M a u b c r R : ℝ}

private theorem rise_gain (hs : StripEntropy S M) (hr : 0 < r)
    (hu : 0 ≤ u) (hu' : u ≤ π) (b c R : ℝ) :
    clip S r u (cross S r R b c) - inner S r R b u =
      r * (∫ y in Ioc 0 (rise r u), fromLeft S r b R c y - fromLeft S r b R b y) := by
  rw [Time.Fixed.inner,clip_sub S r hu (cross_integrable hs ..) (Chord.mixed_integrable hs ..),
    ← intervalIntegral.integral_of_le (rise_nonneg hr.le u),
    integral_rise hr.le hu hu',sq,mul_assoc]
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [fromLeft,cross,Chord.mixed]
  ring

private theorem upper (hs : StripEntropy S M) (hi : Balance S (1/2))
    (hr : 0 < r) (hR : 0 < R) (hb : b ∈ Ioc 0 (1/2:ℝ)) (hc : c ∈ Icc b (1/2)) :
    mixed S r b R c ≤ force S r R c := by
  have h₁ : c ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1.trans_le hc.1,hc.2⟩
  rw [force, hi.same r R hr hR b hb c hc, hi.same r R hr hR c h₁ c ⟨le_rfl,h₁.2⟩]
  exact integral_mono (hi.integrable_right hs.submod hs.site hr hR hb h₁)
    (hi.integrable_right hs.submod hs.site hr hR h₁ h₁)
    (fromRight_mono hs.submod hs.site r R c hb.1 hc.1 (hc.2.trans_lt hi.angle))

theorem gain (hs : StripEntropy S M) (hi : Balance S (1/2))
    (hr : 0 < r) (hR : 0 < R) (hb : b ∈ Ioc 0 (1/2:ℝ)) (hc : c ∈ Icc b (1/2))
    (hu : 0 ≤ u) (hu' : u ≤ π) :
    clip S r u (cross S r R b c) - inner S r R b u ≤
      r*(force S r R c - force S r R b) := by
  have h₁ : c ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1.trans_le hc.1,hc.2⟩
  have h₂ := hi.integrable_left hs.submod hs.site hr hR hb hb
  have h₃ := hi.integrable_left hs.submod hs.site hr hR hb h₁
  rw [rise_gain hs hr hu hu']
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply le_trans _ (sub_le_sub (upper hs hi hr hR hb hc) le_rfl)
  rw [force,mixed,mixed,← integral_sub h₃ h₂]
  exact setIntegral_mono_set (h₃.sub h₂) (.of_forall fun y => sub_nonneg.mpr
    (fromLeft_mono hs.submod hs.site r b hR hb.1 hc.1 (hc.2.trans_lt hi.angle) y))
    (Ioc_subset_Ioi_self.eventuallySubset)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
