module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absorb the missing angular sector without losing the sign of the secant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Real

variable {P F X Z K d u : ℝ}

/-- Keep a fixed part of the secant even when the straight signal is large.
The lower estimate is needed only on the bounded part of that signal. -/
theorem signed (hK : 0 ≤ K) (hx : X ≤ K) (hf : 0 ≤ F)
    (hz : Z ≤ 2*P) (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 ≤ d)
    (hc : F ≤ (1+u)*P + u) (hl : Z ≤ 4*(1+K) → X-F ≤ d) :
    |F-X|/4 - (u*(1+K) + 2*d) ≤ P-X := by
  have hb : 0 ≤ u*(1+K) := by positivity
  rcases le_or_gt Z (4*(1+K)) with hz' | hz'
  · have he := hl hz'
    have hp : |F-X| ≤ F-X+2*d := abs_le.mpr (by constructor <;> linarith)
    rcases le_total P X with h | h
    · have hs := mul_le_mul_of_nonneg_left (h.trans hx) hu
      linarith only [hs,he,hp,hc,hd]
    have hs := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr h)
    have ht := mul_le_mul_of_nonneg_left hx hu
    linarith only [hs,ht,hp,hc,h,hb,hd]
  have hp : 0 ≤ P := by linarith only [hz,hz',hK]
  have hs := mul_le_mul_of_nonneg_right hu' hp
  rcases le_total F X with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hz,hz',hK,hx,hf,hb,hd]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hz,hz',hK,hx,hc,hs,hu',hb,hd]

theorem paid {f w B v : ℝ} (hK : 0 ≤ K) (hx : X ≤ K) (hf : 0 ≤ F)
    (hz : Z ≤ 2*P) (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 ≤ d)
    (hc : F ≤ (1+u)*P + u) (hl : Z ≤ 4*(1+K) → X-F ≤ d)
    (ha : π*(P-X)+π*w+B-v ≤ f) :
    π/4*|F-X| + π*w + B - (v + π*(u*(1+K) + 2*d)) ≤ f := by
  have h := mul_le_mul_of_nonneg_left (signed hK hx hf hz hu hu' hd hc hl) pi_pos.le
  linarith only [ha,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
