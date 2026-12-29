module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Initial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! All interior projections share the same reference value. The
estimate holds with either an absolute or a relative slope error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Relative

open Radial (cut equalForce read)
open UniqueCFT.Selection.WingMotion (freeSlope)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (UnitForce)

variable {S : Finset Sweep.Site → ℝ} {M t b a c d u v δ ε z B r X : ℝ}

/-- Uniform error relative to one common scalar on a compact band. -/
structure Band (S : Finset Sweep.Site → ℝ) (t δ ε z B : ℝ) : Prop where
  lower : 0 < δ
  upper : ε ≤ 1/16
  nonneg : 0 ≤ B
  slope : ∀ b ∈ Icc δ ε, |freeSlope S b t - z| ≤ 8*B

def center (S : Finset Sweep.Site → ℝ) (t z : ℝ) :=
  (straightLog S t - pairLog S t - z)/2

namespace Band

variable (h : Band S t δ ε z B) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2))

include h hs hf hi

theorem square (hb : δ ≤ b) (hu : 4*b ≤ ε) :
    |exp t * equalForce S t b b - center S t z| ≤ 12*B := by
  have h₁ := h.lower.trans_le hb
  have h₂ : b ≤ 4*b := by linarith only [h₁]
  have h₃ := h₁.trans_le h₂
  have h₄ : 4*b ≤ 1/2 := by linarith only [hu,h.upper]
  have h₅ := (Radial.force_ordered hs hf hi (le_refl (1/4:ℝ)) t).fourfold h₁
    (by linarith only [hu,h.upper])
  rw [Radial.mean_eq _ _ h₁,Radial.mean_eq _ _ h₃] at h₅
  unfold center
  refine centered_force (exp_pos _).le h₅ ?_ ?_
    (h.slope _ ⟨hb,h₂.trans hu⟩) (h.slope _ ⟨hb.trans h₂,hu⟩)
  · rw [Radial.slope_eq hs hf hi ⟨h₁,h₂.trans h₄⟩]
    ring
  rw [Radial.slope_eq hs hf hi ⟨h₃,h₄⟩]
  ring

theorem rectangle (ha : δ ≤ a) (hb : δ ≤ b) (hu : 4*a ≤ ε) (hv : 4*b ≤ ε) :
    |exp t * cut S (exp t) (a+b) a - center S t z| ≤ 12*B := by
  have ho := Radial.force_ordered hs hf hi (le_refl (1/4:ℝ)) t
  have hm : 4*max a b ≤ ε := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hc : max a b ≤ 1/4 := by linarith only [hm,h.upper]
  have hd := h.lower.le
  have h₁ := ho.mono δ δ a b hd ha ((le_max_left _ _).trans hc)
    hd hb ((le_max_right _ _).trans hc)
  have h₂ := ho.mono a b (max a b) (max a b) (hd.trans ha) (le_max_left _ _) hc
    (hd.trans hb) (le_max_right _ _) hc
  exact abs_le.mpr ⟨(abs_le.mp (h.square hs hf hi le_rfl
    (by linarith only [ha,hu]))).1.trans
      (sub_le_sub (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) le_rfl).trans
      (abs_le.mp (h.square hs hf hi (ha.trans (le_max_left _ _)) hm)).2⟩

theorem range (ha : δ ≤ a) (hb : δ ≤ b-a) (hu : 4*b ≤ ε) :
    |exp t * cut S (exp t) b a - center S t z| ≤ 12*B := by
  have h₁ := h.rectangle hs hf hi ha hb (by linarith only [hb,hu,h.lower])
    (by linarith only [ha,hu,h.lower])
  rwa [add_sub_cancel] at h₁

end Band
end Relative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
