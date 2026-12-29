module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Quarter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds

/-! Comparing two joins on the same shorter arc cancels the projected
reference. The dependence on the shorter turn is integrable under
the uniform law for splitting an angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet (UnitForce)
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean splitForce)

variable {S : Finset Sweep.Site → ℝ} {M t a b c d u v ε z H X p : ℝ}

theorem band (hp : 0 < p) (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : 0 ≤ H)
    (hs : ∀ c ∈ Ioc 0 ε, |freeSlope S c t-z| ≤ 8*H*(c/ε)^(-p)) (ha : 0 < a) :
    Band S t (a/8) ε z ((8:ℝ)^p*H*(a/ε)^(-p)) := by
  have hε' := hε.1
  refine ⟨by positivity,hε.2,by positivity,fun c hc => ?_⟩
  have ha' : 0 < a/8 := by positivity
  refine (hs c ⟨ha'.trans_le hc.1,hc.2⟩).trans ?_
  have hq := rpow_le_rpow_of_nonpos (div_pos ha' hε')
    (div_le_div_of_nonneg_right hc.1 hε'.le) (neg_nonpos.mpr hp.le)
  refine (mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) hn)).trans_eq ?_
  rw [show a/8/ε = (a/ε)/8 by ring,div_rpow (by positivity) (by norm_num),
    rpow_neg (by norm_num : (0:ℝ) ≤ 8),div_inv_eq_mul]
  ring

variable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2))
    (hp : p ∈ Ioo (0:ℝ) 1) (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : 0 ≤ H)
    (h : ∀ c ∈ Ioc 0 ε, |freeSlope S c t-z| ≤ 8*H*(c/ε)^(-p))
    (hX : exp t ≤ X)

include hs hf hi hp hε hn h hX

theorem order (ha : 0 < a) (hc : 0 < c) (hau : a ≤ u) (hcv : c ≤ v)
    (hu : 4*u ≤ ε) (hv : 4*v ≤ ε) :
    exp t * Same.force S (exp t) X a c - exp t * Same.force S (exp t) X u v ≤
      456 * ((8:ℝ)^p*H*(min a c/ε)^(-p)) := by
  let d := min a c/4
  have h₀ := lt_min ha hc
  have hd : 0 < d := by unfold d; positivity
  have ha' : 2*d ≤ a := by unfold d; linarith only [min_le_left a c,ha]
  have hc' : 2*d ≤ c := by unfold d; linarith only [min_le_right a c,hc]
  have h₁ : 2*(min a c/8) ≤ d := le_of_eq (by unfold d; ring)
  have h₂ : 16*d ≤ ε := by unfold d; linarith only [min_le_left a c,hau,hu]
  have hb := band hp.1 hε hn h h₀
  have hl := hb.cap hs hf hi hX h₁ h₂ ha' hc'
    (by linarith only [hau,hu]) (by linarith only [hcv,hv])
  have hr := hb.cap hs hf hi hX h₁ h₂ (ha'.trans hau) (hc'.trans hcv) hu hv
  have hm := Same.cap_anti hs (exp_pos t) ⟨hd,by linarith only [h₂,hε.2]⟩
    (by linarith only [ha',hd]) hau (by linarith only [hu,hε.2,pi_gt_three])
    hc hcv (by linarith only [hv,hε.2,pi_gt_three]) X
  linarith only [hm,(abs_le.mp hl).2,(abs_le.mp hr).1]

theorem compare (hb : 0 < b) (hu : 16*b ≤ ε) :
    |exp t * Same.force S (exp t) X b b - exp t * mean (Same.force S (exp t) X) b| ≤
      2*(exp t * mean (Same.force S (exp t) X) (4*b) -
        exp t * mean (Same.force S (exp t) X) b) +
      Quarter.K p * (456 * ((8:ℝ)^p*H*(b/ε)^(-p))) := by
  let F := fun a c => exp t * Same.force S (exp t) X a c
  have hi' (u : ℝ) (h' : u ∈ Ioc 0 (4*b)) :
      IntervalIntegrable (splitForce F u) volume 0 1 :=
    (Same.split_integrable hs hf hi (exp_pos t) hX
      ⟨h'.1,by linarith only [h'.2,hu,hε.2]⟩).const_mul _
  have hε' := hε.1
  have hm (u : ℝ) : mean F u = exp t * mean (Same.force S (exp t) X) u :=
    intervalIntegral.integral_const_mul _ _
  rw [← hm,← hm]
  refine Quarter.bound hp.1 hp.2 hb (by positivity) hi' ?_
  intro a c u v ha hc hau hcv h₁ h₂
  have hm' := order hs hf hi hp hε hn h hX ha hc hau hcv
    (by linarith only [h₁,hu]) (by linarith only [h₂,hu])
  refine hm'.trans_eq ?_
  rw [show min a c/ε = b/ε*(min a c/b) by field_simp,
    mul_rpow (by positivity) (div_nonneg (le_min ha.le hc.le) hb.le)]
  ring

theorem pair (hd : d ∈ Ioc 0 (b/2)) (hb : 16*b ≤ ε) :
    |outer S (exp t) X b d + single S (exp t) b d -
        (straightLog S t - pairLog S t - cos d*z) + exp t*Same.force S (exp t) X b b| ≤
      288 * ((8:ℝ)^p*H*(d/ε)^(-p)) := by
  have hh := band hp.1 hε hn h hd.1
  have h₁ : 2*(d/8) ≤ d := by linarith only [hd.1]
  have h₂ : 2*d ≤ b := by linarith only [hd.2]
  have h₃ : 4*b ≤ ε := by linarith only [hb,hd.1,hd.2]
  have hm := hh.cap hs hf hi hX h₁ (by linarith only [hd.1,hd.2,hb]) h₂ h₂ h₃ h₃
  have ht := hh.initial hs hf hi h₁ h₂ h₃
  rw [Same.cap_eq] at hm
  unfold center at hm ht
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith only [hm.1,hm.2,ht.1,ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative
end
