module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Guide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The angular radius of a disk with diameter along a meridian
is the sum of the two arctangents of the scaled semidiameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (belt widths)

variable {θ r s d : ℝ} {p q : ℝ → ℝ}

def turn (θ : ℝ) (p : ℝ → ℝ) (r : ℝ) :=
  arctan (Level.orbit (θ,r)*p r/2)

theorem turned (ht : θ ∈ belt) (hp : Growing p)
    (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    turn θ p s - turn θ p r ∈ Icc ((s-r)/1000) (50*(s-r)) := by
  have hh := zoom_change ht hr hs he
  have hv := hp.strict hr hs he
  have hl := hp.steady s hs r hr
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hv),abs_of_pos (sub_pos.mpr he)] at hl
  have h₁ := mul_le_mul hh.1 (hp.bounds r hr).1 (by norm_num) (by linarith only [hh.1,he])
  have h₂ := mul_nonneg (show 0 ≤ Level.orbit (θ,s) by linarith only [(zoom ht hs).1])
    (sub_nonneg.mpr hv.le)
  have h₃ := mul_le_mul hh.2 (hp.bounds r hr).2 (by linarith only [(hp.bounds r hr).1])
    (by linarith only [he])
  have h₄ := mul_le_mul (zoom ht hs).2 hl (sub_nonneg.mpr hv.le) (by norm_num)
  have ha : 0 ≤ Level.orbit (θ,r)*p r/2 :=
    div_nonneg (mul_nonneg (by linarith only [(zoom ht hr).1])
      (by linarith only [(hp.bounds r hr).1])) zero_le_two
  have hb : Level.orbit (θ,s)*p s/2 ≤ 1 := by
    linarith only [mul_le_mul (zoom ht hs).2 (hp.bounds s hs).2
      (by linarith only [(hp.bounds s hs).1]) (by norm_num)]
  have hw := turn_rate ha hb (by linarith only [h₁,h₂,he])
  unfold turn
  exact ⟨by linarith only [hw.1,h₁,h₂],by linarith only [hw.2,h₃,h₄,he]⟩

theorem turn_steady (ht : θ ∈ belt) (hp : Growing p) : Steady 50 (turn θ p) := by
  intro r hr s hs
  rw [Real.dist_eq]
  rcases lt_trichotomy r s with he|he|he
  · rw [abs_of_neg (sub_neg.mpr he),neg_sub]
    exact abs_le.mpr (by constructor <;> linarith only [(turned ht hp hr hs he).1,
      (turned ht hp hr hs he).2,he])
  · simp [he]
  rw [abs_of_pos (sub_pos.mpr he)]
  exact abs_le.mpr (by constructor <;> linarith only [(turned ht hp hs hr he).1,
    (turned ht hp hs hr he).2,he])

theorem line_size (θ v : ℝ) (p q : ℝ → ℝ) (r : ℝ) :
    radialSize θ (line v p q) r = turn θ p r + turn θ q r := by
  simp only [radialSize,line,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,turn]
  rcases le_total 0 ((p r-q r)/2) with he|he
  · rw [abs_of_nonneg he,show (p r+q r)/2+(p r-q r)/2 = p r by ring,
      show (p r+q r)/2-(p r-q r)/2 = q r by ring]
  rw [abs_of_nonpos he,show (p r+q r)/2+ -((p r-q r)/2) = q r by ring,
    show (p r+q r)/2- -((p r-q r)/2) = p r by ring,add_comm]

theorem wide (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (v u w : ℝ) :
    Wide θ (line v (exit θ d u v) (exit θ d w (v+π))) := by
  have hp := growing ht hd u v
  have hq := growing ht hd w (v+π)
  constructor
  · intro r hr
    dsimp only [line]
    rw [dist_line,abs_of_nonneg (by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1])]
    ring
  · intro r hr s hs he
    rw [line_size,line_size]
    linarith only [(turned ht hp hr hs he).1,(turned ht hq hr hs he).1,he]
  · intro r hr s hs
    rw [line_size,line_size]
    refine (dist_add_add_le ..).trans ((add_le_add (turn_steady ht hp r hr s hs)
      (turn_steady ht hq r hr s hs)).trans ?_)
    linarith only [abs_nonneg (r-s)]
  · intro r hr
    have h := Data.mk ht hd hr
    have hl := abs_le.mp (h.ray_gap u v)
    have hu := abs_le.mp (h.ray_gap w (v+π))
    dsimp only [line]
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hl,hu,h.offset_bounds.2]
  intro r hr
  dsimp only [line]
  exact ⟨by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1],
    by linarith only [(hp.bounds r hr).2,(hq.bounds r hr).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
