module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterate at finitely many halved parameters. The number of
steps can be prescribed first and the moment order chosen last. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

variable {P u G A B l : ℝ} {n m j : ℕ}

theorem gain (hp : 1 ≤ P) (hl : P^3 ≤ 32*l)
    (ha : 0 ≤ A) (ha' : 32*A*2^n ≤ P) (hj : j ≤ n) :
    A * (1/(1/(2^j*P))) ≤ l/P := by
  have h := zero_lt_one.trans_le hp
  rw [one_div_one_div,le_div_iff₀ h]
  have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hj)
    (show 0 ≤ 32*A by positivity)).trans ha'
  linarith only [hl,mul_le_mul_of_nonneg_right hc (sq_nonneg P)]

theorem remainder (hp : 1 ≤ P) (hu : 0 ≤ u) (hu' : u ≤ 2*P^4)
    (hb : 0 ≤ B) (hb' : 64*B ≤ P) (hm : n+25 ≤ m) (j : ℕ) :
    B * u^6 * (1/(2^j*P))^m ≤ 1/P^n := by
  have h := zero_lt_one.trans_le hp
  have ht : 1/(2^j*P) ≤ 1/P :=
    one_div_le_one_div_of_le h (le_mul_of_one_le_left h.le (one_le_pow₀ one_le_two))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 6) hb)
    (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)).trans ?_
  rw [one_div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ hp hm)
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ P^24 * P^n by positivity)]

theorem halve (hp : 1 ≤ P) (hl : P^3 ≤ 32*l) (hl' : 1 ≤ l) (hg : 0 ≤ G)
    (ha : 0 ≤ A) (ha' : 32*A*2^n ≤ P) (hu : 0 ≤ u) (hu' : u ≤ 2*P^4)
    (hb : 0 ≤ B) (hb' : 64*B ≤ P) (hm : n+25 ≤ m)
    (F : ℝ → ℝ) (hf : ∀ t, 0 < t → 0 ≤ F t)
    (h : ∀ t : ℝ, 0 < t → l * F t ≤ A * (1/t) * F (t/2) + B * u^6 * t^m * G)
    (hj : j ≤ n) :
    F (1/(2^j*P)) ≤ F (1/(2^(j+1)*P))/P + G/P^n := by
  have hP := zero_lt_one.trans_le hp
  have he : (1/(2^j*P))/2 = 1/(2^(j+1)*P) := by rw [pow_succ]; field_simp
  have he' := h (1/(2^j*P)) (by positivity)
  rw [he] at he'
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hl')
  rw [mul_add]
  refine he'.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right (gain hp hl ha ha' hj)
      (hf _ (by positivity))).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_right (remainder hp hu hu' hb hb' hm j) hg).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact le_mul_of_one_le_left (by positivity) hl'

theorem iteration (hp : 1 ≤ P) (hg : 0 ≤ G)
    (F : ℝ → ℝ) (hf : ∀ t, 0 < t → F t ≤ G)
    (h : ∀ j : ℕ, j ≤ n → F (1/(2^j*P)) ≤ F (1/(2^(j+1)*P))/P + G/P^n) :
    F (1/P) ≤ ((n:ℝ)+1) * G / P^n := by
  have hP := zero_lt_one.trans_le hp
  have h' (k j : ℕ) (hj : j+k = n) :
      F (1/(2^j*P)) ≤ ((k:ℝ)+1) * G / P^k := by
    induction k generalizing j with
    | zero => simpa using hf (1/(2^j*P)) (by positivity)
    | succ k ih =>
      have he := ih (j+1) (by omega)
      refine (h j (by omega)).trans ((add_le_add
        (div_le_div_of_nonneg_right he hP.le)
        (div_le_div_of_nonneg_left hg (by positivity)
          (pow_le_pow_right₀ hp (show k+1 ≤ n by omega)))).trans_eq ?_)
      rw [Nat.cast_succ,pow_succ]
      field_simp
  simpa using h' n 0 (zero_add _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
