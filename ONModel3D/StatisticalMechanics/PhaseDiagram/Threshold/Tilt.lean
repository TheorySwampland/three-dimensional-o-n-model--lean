module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Coefficient
public import Mathlib.Algebra.Order.Monovary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The decreasing tilt in the radial coefficients, continuity/star.md,
lines 24–28 and 38. Summation against the weights is unnormalised. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

theorem tilt_le {a f w : ℕ → ℝ} {A F W P : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hf : Monotone f) (hw : Antitone w)
    (hs : HasSum a A) (hsf : HasSum (fun i => a i * f i) F)
    (hsw : HasSum (fun i => a i * w i) W)
    (hsp : HasSum (fun i => a i * w i * f i) P) : P * A ≤ F * W := by
  have h : P * A + A * P ≤ F * W + W * F := by
    refine hasSum_le (fun i => ?_) ((hsp.mul_right A).add (hs.mul_right P))
      ((hsf.mul_right W).add (hsw.mul_right F))
    refine hasSum_le (fun j => ?_)
      ((hs.mul_left (a i * w i * f i)).add (hsp.mul_left (a i)))
      ((hsw.mul_left (a i * f i)).add (hsf.mul_left (a i * w i)))
    have hij := mul_le_mul_of_nonneg_left
      ((hf.antivary hw).mul_add_mul_le_mul_add_mul i j) (mul_nonneg (ha i) (ha j))
    rw [mul_add, mul_add] at hij
    exact (le_of_eq (by ac_rfl)).trans (hij.trans_eq (by ac_rfl))
  rw [mul_comm A, mul_comm W] at h
  rw [← two_mul, ← two_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num)

variable {n : ℕ} {t : ℝ}

def radialTerm (n : ℕ) (t : ℝ) (j : ℕ) : ℝ := coeff n j * t^j

def tilt (n j : ℕ) : ℝ := n / ((n:ℝ)+2*j)

theorem radialTerm_nonneg (hn : 0 < n) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ radialTerm n t j := mul_nonneg (coeff_pos hn j).le (pow_nonneg ht j)

theorem radialTerm_sum (hn : 0 < n) (t : ℝ) : HasSum (radialTerm n t) (part n t) :=
  (coeff_summable hn t).hasSum

theorem tilt_antitone (hn : 0 < n) : Antitone (tilt n) := by
  intro i j hij
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_le_div_of_nonneg_left hn'.le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num)) _)

theorem radialTerm_tilt (hn : 0 < n) (t : ℝ) (j : ℕ) :
    radialTerm n t j * tilt n j = radialTerm (n+2) t j := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [radialTerm,tilt,radialTerm,← div_mul_cancel₀ (coeff (n+2) j) hn'.ne',
    coeff_shift]
  ring

theorem radialTerm_first (hn : 0 < n) (t : ℝ) :
    HasSum (fun k : ℕ => radialTerm n t k * (2*k)) (t * part (n+2) t / n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := ((radialTerm_sum (show 0 < n+2 by omega) t).mul_left t).div_const (n:ℝ)
  have hs : HasSum (fun k : ℕ => radialTerm n t (k+1) * (2*(↑(k+1:ℕ):ℝ)))
      (t * part (n+2) t / n) := by
    refine h.congr_fun fun k => ?_
    rw [radialTerm,coeff_succ,pow_succ,radialTerm, mul_div_assoc,
      mul_div_right_comm, coeff_shift, Nat.cast_add, Nat.cast_one]
    field_simp
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => radialTerm n t k * (2*k)) 1).mp hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
