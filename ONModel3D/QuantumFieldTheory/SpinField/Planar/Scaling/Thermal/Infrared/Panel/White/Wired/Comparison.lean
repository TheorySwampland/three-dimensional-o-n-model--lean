module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both square roots of the actual susceptibility row are positive.
Comparisons only use sites no farther than its outer endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget
open NonGaussian.Threshold (axial boxDensity)
open NonGaussian.Qualification (amplitude)
open Thermal.Length (in_band)

variable {α C : ℝ} {β : Length.Band} {s d a : ℕ}

theorem level_sq_le (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hd : s ≤ d) :
    Length.Weak.level β s ^ 2 ≤ C * axial (XY.freeState β) s := by
  rw [Length.Weak.level_sq (in_band β.property)]
  exact (h.density s hs hd).2

theorem leg_pos (β : Length.Band) (s : ℕ) : 0 < Plan.Scale.leg (XY.freeState β) s :=
  Real.sqrt_pos.mpr ((Length.Return.Active.band β).axial_pos _)

theorem leg_sq (β : Length.Band) (s : ℕ) :
    Plan.Scale.leg (XY.freeState β) s ^ 2 = axial (XY.freeState β) s :=
  Real.sq_sqrt ((Length.Return.Active.band β).axial_nonneg _)

theorem ratio (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hd : s ≤ d) :
    Length.Weak.level β d / Length.Weak.level β s ≤
      C * Plan.Scale.leg (XY.freeState β) d / Plan.Scale.leg (XY.freeState β) s := by
  have hc := zero_lt_one.trans_le h.constant
  have ha : Plan.Scale.leg (XY.freeState β) s ≤ Real.sqrt C * Length.Weak.level β s := by
    change _ ≤ Real.sqrt C * Real.sqrt (boxDensity (XY.freeState β) s)
    rw [Plan.Scale.leg,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (h.density s hs hd).1
  have hb : Length.Weak.level β d ≤ Real.sqrt C * Plan.Scale.leg (XY.freeState β) d := by
    change Real.sqrt (boxDensity (XY.freeState β) d) ≤ _
    rw [Plan.Scale.leg,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (h.density d (hs.trans hd) le_rfl).2
  rw [div_le_div_iff₀ (Length.Weak.level_pos (in_band β.property) hs) (leg_pos β _)]
  have he := leg_pos β d
  refine (mul_le_mul hb ha (leg_pos β s).le (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc.le,mul_assoc]

theorem dilation (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hsd : s ≤ d) (hd : d ≤ a * s) :
    amplitude (XY.freeState β) s ≤ C * (a:ℝ) ^ 2 * amplitude (XY.freeState β) d := by
  have ha := h.free.amplitude_pos d
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₁ : 1 ≤ (d:ℝ) / s := (one_le_div hs').mpr (Nat.cast_le.mpr hsd)
  have h₂ : (d:ℝ) / s ≤ a := (div_le_iff₀ hs').mpr (by exact_mod_cast hd)
  apply (div_le_iff₀ ha).mp
  apply (h.harmonic s d hs hsd le_rfl).trans
  refine mul_le_mul_of_nonneg_left ?_ (zero_lt_one.trans_le h.constant).le
  have hu := Real.rpow_le_rpow_of_exponent_le h₁
    (show (3:ℝ)/2-α ≤ (2:ℕ) by push_cast; linarith [h.pos])
  rw [Real.rpow_natCast] at hu
  exact hu.trans (pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ _)

theorem short (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hsd : s ≤ d) (hd : d ≤ a * s)
    (N : ℕ) : mass β s d N * amplitude (XY.freeState β) s ≤ C * (a:ℝ) ^ 2 * amplitude (XY.freeState β) d :=
  (mul_le_of_le_one_left (h.free.amplitude_pos s).le (mass_le_one hsd N)).trans
    (dilation h hs hsd hd)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
