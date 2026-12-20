module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Tilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Dimension comparison of the radial response by decreasing tilts.
The strict comparison uses the positive term at index one when t > 0.
See continuity/star.md, lines 24–42. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

variable {n : ℕ} {t : ℝ}

private theorem tilted_sum (hn : 0 < n) (t : ℝ) :
    HasSum (fun i => radialTerm n t i * tilt n i) (part (n+2) t) :=
  (radialTerm_sum (show 0 < n+2 by omega) t).congr_fun (radialTerm_tilt hn t)

theorem gain_shift (hn : 0 < n) (ht : 0 ≤ t) : gain (n+2) t ≤ gain n t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [gain_zero,gain_zero]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (by omega))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp := part_pos hn ht.le
  have hq := part_pos (show 0 < n+2 by omega) ht.le
  have h := tilt_le (radialTerm_nonneg hn ht.le)
    (show Monotone (fun k : ℕ => (2:ℝ)*k) from
      fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
    (tilt_antitone hn) (radialTerm_sum hn t) (radialTerm_first hn t)
    (tilted_sum hn t) ((radialTerm_first (show 0 < n+2 by omega) t).congr_fun
      (fun i => by rw [radialTerm_tilt hn]))
  rw [gain,gain]
  field_simp at h ⊢
  exact h

theorem gain_le (hn : 0 < n) (ht : 0 ≤ t) (k : ℕ) : gain (n+2*k) t ≤ gain n t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (gain_shift (by omega) ht).trans ih

private theorem tilt_le_tilt (hn : 0 < n) (j : ℕ) : tilt n j ≤ tilt (n+2) j := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [tilt,tilt,Nat.cast_add,Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) j]

private theorem tilt_one (hn : 0 < n) : tilt n 1 < tilt (n+2) 1 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [tilt,tilt,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem gain_strict (hn : 0 < n) (ht : 0 < t) :
    (n:ℝ) * gain n t < (n+2:ℝ) * gain (n+2) t := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₂ : 0 < n+2 := by omega
  have hp := part_pos hn ht.le
  have hq := part_pos hn₂ ht.le
  let b (i : ℕ) := radialTerm (n+2) t i * tilt n i
  have hle (i : ℕ) : b i ≤ radialTerm (n+4) t i :=
    (mul_le_mul_of_nonneg_left (tilt_le_tilt hn i)
      (radialTerm_nonneg hn₂ ht.le i)).trans_eq (radialTerm_tilt hn₂ t i)
  have hlt : b 1 < radialTerm (n+4) t 1 :=
    (mul_lt_mul_of_pos_left (tilt_one hn)
      (show 0 < radialTerm (n+2) t 1 from mul_pos (coeff_pos hn₂ 1)
        (pow_pos ht _))).trans_eq (radialTerm_tilt hn₂ t 1)
  have hs := radialTerm_sum (show 0 < n+4 by omega) t
  have hb : Summable b := .of_nonneg_of_le (fun i => mul_nonneg
    (radialTerm_nonneg hn₂ ht.le i) (show 0 ≤ tilt n i by unfold tilt; positivity))
    hle hs.summable
  have hd := (Summable.tsum_lt_tsum hle hlt hb hs.summable).trans_eq hs.tsum_eq
  have h := tilt_le (radialTerm_nonneg hn ht.le)
    (show Monotone (fun i => -tilt n i) from fun _ _ hi => neg_le_neg (tilt_antitone hn hi))
    (tilt_antitone hn) (radialTerm_sum hn t)
    ((tilted_sum hn t).neg.congr_fun (fun i => mul_neg _ _))
    (tilted_sum hn t) (hb.hasSum.neg.congr_fun
      (fun i => by rw [mul_neg,radialTerm_tilt hn]))
  rw [neg_mul,neg_mul,neg_le_neg_iff] at h
  have hx := h.trans_lt (mul_lt_mul_of_pos_right hd hp)
  rw [gain,gain,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  rw [pow_two,mul_comm (part n t)]
  exact hx

theorem gain_lt_inv (hn : 0 < n) (ht : 0 < t) : gain n t < 1 / (n:ℝ) := by
  have hs := gain_step hn ht.le
  have h := mul_pos (mul_pos ht (gain_pos hn ht.le))
    (gain_pos (show 0 < n+2 by omega) ht.le)
  rw [lt_div_iff₀' (Nat.cast_pos.mpr hn)]
  exact (lt_add_of_pos_right _ h).trans_eq hs.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
