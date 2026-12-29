module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the initial cap the common reference is projected by the
cosine of the cut angle. This factor survives a change of aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative.Band

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet (UnitForce)

variable {S : Finset Sweep.Site → ℝ} {M t b d δ ε z B : ℝ}

theorem initial (h : Band S t δ ε z B) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2)) (hd : 2*δ ≤ d)
    (hdb : 2*d ≤ b) (hb : 4*b ≤ ε) :
    |single S (exp t) b d - center S t (cos d*z)| ≤ 60*B := by
  have hd' : d ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by linarith only [hd,h.lower],by linarith only [h.upper,hb,hdb]⟩
  have he : single S (exp t) (2*d) d - center S t (cos d*z) =
      cos d * (exp t * Radial.equalForce S t d d - center S t z) := by
    unfold center
    linarith only [single_mid hs hf hi hd' t]
  have hm : |single S (exp t) (2*d) d - center S t (cos d*z)| ≤ 12*B := by
    rw [he,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (h.square hs hf hi (by linarith only [hd,h.lower])
        (by linarith only [hdb,hb,hd,h.lower]))
  have h₁ := h.range hs hf hi (show δ ≤ 3*d/2 by linarith only [hd,h.lower])
    (show δ ≤ 2*d - 3*d/2 by linarith only [hd]) (by linarith only [hdb,hb])
  have h₂ := h.range hs hf hi (show δ ≤ 3*d/2 by linarith only [hd,h.lower])
    (show δ ≤ b - 3*d/2 by linarith only [hd,hdb]) hb
  have h₃ := single_loss hs hf hi (exp_pos t) hd'.1 hdb (by linarith only [hb,h.upper])
  rw [abs_le] at hm h₁ h₂ ⊢
  constructor <;> linarith only [hm.1,hm.2,h₁.1,h₂.2,h₃.1,h₃.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative.Band
end
