module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The force ordered in both turns supplies the physical input to
the two-jump estimate. Either straight wing has zero charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder UniqueCFT.Selection.WingMotion
open Potential.Slide (Ordered splitForce)

/-- Same-sign force at equal log radii, indexed by the two turns. -/
def equalForce (S : Finset Sweep.Site → ℝ) (t a b : ℝ) :=
  cut S (exp t) (a+b) a

variable {S : Finset Sweep.Site → ℝ} {M L B : ℝ}

theorem force_split (S : Finset Sweep.Site → ℝ) (t L : ℝ) :
    splitForce (equalForce S t) L = fun x => cut S (exp t) L (L*x) := by
  funext x
  rw [splitForce,equalForce,show L*x + L*(1-x) = L by ring]

theorem mean_eq (S : Finset Sweep.Site → ℝ) (t : ℝ) (hL : 0 < L) :
    Potential.Slide.mean (equalForce S t) L = read S L t := by
  rw [Potential.Slide.mean, force_split,read,intervalIntegral.integral_comp_mul_left _ hL.ne',
    mul_zero,mul_one,smul_eq_mul,div_eq_inv_mul]

variable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : Fillet.UnitForce S (1/2))

include hs hf hi

theorem force_ordered (hB : B ≤ 1/4) (t : ℝ) : Ordered (equalForce S t) B := by
  constructor
  · intro x y u v hx hxu hu hy hyv hv
    have he : x+y ≤ u+v := add_le_add hxu hyv
    have hsmall : u+v ≤ 1/2 := by linarith only [hu,hv,hB]
    rcases (add_nonneg hx hy).eq_or_lt with hz | hz
    · have hx' : x = 0 := by linarith only [hz,hx,hy]
      have hh : equalForce S t x y = 0 := by simp [equalForce,hx',cut,split,bend]
      rw [hh]
      rcases he.eq_or_lt with hu' | hu'
      · have hu'' : u = 0 := by linarith only [hz,hu',hx,hxu,hy,hyv]
        simp [equalForce,hu'',cut,split,bend]
      exact cut_nonneg hs hf hi (exp_pos _) ⟨hz.trans_lt hu',hsmall⟩ u
        ⟨hx.trans hxu, le_add_of_nonneg_right (hy.trans hyv)⟩
    have hx' : x+y ∈ Ioc 0 (1/2:ℝ) := ⟨hz,he.trans hsmall⟩
    have hu' : u+y ∈ Ioc 0 (1/2:ℝ) :=
      ⟨hz.trans_le (by linarith only [hxu]),by linarith only [hyv,hsmall]⟩
    have hv' : u+v ∈ Ioc 0 (1/2:ℝ) := ⟨hz.trans_le he,hsmall⟩
    have hm := cut_mono hs hf hi (exp_pos t) hx' hu'
      (add_le_add_left hxu y) y ⟨hy,le_add_of_nonneg_left hx⟩
    have hr := cut_reflect hs hf hi (exp_pos t) hx' y ⟨hy,le_add_of_nonneg_left hx⟩
    have hr' := cut_reflect hs hf hi (exp_pos t) hu' y ⟨hy,le_add_of_nonneg_left (hx.trans hxu)⟩
    rw [← hr,← hr',add_sub_cancel_right,add_sub_cancel_right] at hm
    exact hm.trans (cut_mono hs hf hi (exp_pos t) hu' hv'
      (add_le_add_right hyv u) u ⟨hx.trans hxu,le_add_of_nonneg_right hy⟩)
  · intro b hb
    rw [force_split]
    simpa only [cut,zero_div, div_self hb.1.ne'] using
      (split_integrable hb.1.le (Arc.integrable hs (exp t) b)
        (exp t) (Arc.c S (exp t) b) (stripCeiling S / 2)).comp_mul_left (c := b)

theorem force_mean (t : ℝ) (hL : L ∈ Ioc 0 (1/2:ℝ)) :
    freeSlope S L t = straightLog S t - pairLog S t - 2*exp t * Potential.Slide.mean (equalForce S t) L := by
  rw [mean_eq S t hL.1]
  exact slope_eq hs hf hi hL t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
