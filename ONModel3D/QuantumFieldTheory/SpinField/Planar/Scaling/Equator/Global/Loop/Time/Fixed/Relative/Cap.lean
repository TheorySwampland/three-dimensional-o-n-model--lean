module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-! The cosine contribution common to the two caps cancels in the
tail. This bounds the entire unused projection uniformly in the
second radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative.Band

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet (UnitForce)

variable {S : Finset Sweep.Site → ℝ} {M t a c d δ ε z B X : ℝ}
    (h : Band S t δ ε z B) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2))

include h hs hf hi

theorem middle_upper (hd : 2*δ ≤ d) (hu : 16*d ≤ ε) :
    Same.cap S (exp t) (exp t) (2*d) (2*d) d ≤ (1-cos d)*z/2+96*B := by
  have hd' : 0 < d := by linarith only [h.lower,hd]
  have h₁ := h.range hs hf hi (show δ ≤ 2*d by linarith only [hd,hd'])
    (show δ ≤ 4*d - 2*d by linarith only [hd,hd']) (by linarith only [hu])
  have h₂ := h.range hs hf hi (show δ ≤ d by linarith only [hd,hd'])
    (show δ ≤ 4*d - d by linarith only [hd,hd']) (by linarith only [hu])
  have h₃ := h.initial hs hf hi hd (show 2*d ≤ 4*d by linarith only [hd'])
    (by linarith only [hu])
  have h₄ : |cos d * (exp t * Radial.cut S (exp t) (4*d) d - center S t z)| ≤ 12*B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans h₂
  have he : exp t*(2*exp t*rootMean S (exp t) - stripCeiling S) =
      straightLog S t - pairLog S t := by
    unfold straightLog pairLog contactRate stripGap
    ring
  rw [cap_moment hs hf (exp_pos t) hd' (by linarith only [hu,h.upper]),he]
  unfold center at h₁ h₃ h₄
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₃).1,(abs_le.mp h₄).2]

theorem tail (hX : exp t ≤ X) (hd : 2*δ ≤ d) (hu : 16*d ≤ ε)
    (ha : 2*d ≤ a) (hc : 2*d ≤ c) (ha' : 4*a ≤ ε) (hc' : 4*c ≤ ε) :
    Same.cap S (exp t) X a c d - single S (exp t) a d +
      exp t*Same.force S (exp t) X a c ∈ Icc 0 (168*B) := by
  have hr := exp_pos t
  have hd' : 0 < d := by linarith only [h.lower,hd]
  have he := mul_pos zero_lt_two hd'
  have h₁ : a ∈ Ioc (0:ℝ) (1/2) :=
    ⟨he.trans_le ha,by linarith only [ha',h.upper]⟩
  have h₂ : c ∈ Ioo (0:ℝ) π :=
    ⟨he.trans_le hc,by linarith only [hc',h.upper,pi_gt_three]⟩
  have h₃ : a+c ≤ 1/2 := by linarith only [ha',hc',h.upper]
  have h₄ : d ≤ 2*d := by linarith only [hd']
  obtain ⟨hj,hj'⟩ := Same.identity hs hf hi hr h₁.1 h₂.1 h₃
    (Same.circle hf hr h₁.1 h₂.1 h₃)
  have ht := Same.tail_le hs hi hr h₁ h₂ hX ⟨hd',h₄.trans ha⟩ hj
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [hj']
  have hm := (Same.cap_anti hs hr ⟨hd',h₄.trans (ha.trans h₁.2)⟩ h₄ ha
    (by linarith only [h₁.2,pi_gt_three]) he hc h₂.2 (exp t)).trans
    (h.middle_upper hs hf hi hd hu)
  have hf₁ := h.initial hs hf hi hd ha ha'
  have hf₂ := h.rectangle hs hf hi (le_trans (by linarith only [hd,hd']) ha)
    (le_trans (by linarith only [hd,hd']) hc) ha' hc'
  unfold center at hf₁ hf₂
  linarith only [hm,(abs_le.mp hf₁).1,(abs_le.mp hf₂).2]

theorem cap (hX : exp t ≤ X) (hd : 2*δ ≤ d) (hu : 16*d ≤ ε)
    (ha : 2*d ≤ a) (hc : 2*d ≤ c) (ha' : 4*a ≤ ε) (hc' : 4*c ≤ ε) :
    |Same.cap S (exp t) X a c d - center S t (cos d*z) +
      exp t*Same.force S (exp t) X a c| ≤ 228*B := by
  have ht := h.tail hs hf hi hX hd hu ha hc ha' hc'
  have hh := abs_le.mp (h.initial hs hf hi hd ha ha')
  exact abs_le.mpr ⟨by linarith only [ht.1,hh.1,h.nonneg],by linarith only [ht.2,hh.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative.Band
end
