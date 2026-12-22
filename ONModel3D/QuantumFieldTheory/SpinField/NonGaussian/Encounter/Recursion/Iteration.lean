module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iteration in the unit (r/R)³ Y Vᵣ. The child volumes sum exactly
to the parent volume. Only the factor Vᵣ is needed for contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion

variable {L m R : ℕ} {Y K : ℝ} {V : ℕ → ℝ} {W : (Sample → ℝ) →ₗ[ℝ] ℝ}

def localConstant (m : ℕ) (K : ℝ) : ℝ := 2 * (1 + tupleFactor m) * K

theorem localConstant_pos (m : ℕ) (hK : 0 < K) : 0 < localConstant m K := by
  have h := tupleFactor_nonneg m
  unfold localConstant
  positivity

private theorem combine {B F T Z v : ℝ} (hm : 3 ≤ m) (hv : 0 < v)
    (hb : nearFactor m * B ≤ localConstant m K * Z * v / 2)
    (hf : F ≤ K * Z) (ht : T ≤ K * Z * v ^ (m - 1)) :
    nearFactor m * B + v * F + (tupleFactor m / v^(m-2)) * T ≤
      localConstant m K * Z * v := by
  have hp := tupleFactor_nonneg m
  have hterm : (tupleFactor m / v^(m-2)) * T ≤ tupleFactor m * K * Z * v := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ tupleFactor m / v^(m-2))).trans_eq ?_
    rw [show m - 1 = m - 2 + 1 by omega, pow_succ, div_mul_eq_mul_div]
    apply (div_eq_iff (pow_pos hv _).ne').mpr
    ring
  unfold localConstant at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hf hv.le, hterm]

private theorem child_bound {l : ℕ} (hK : 0 < K) (hY : 0 < Y) (o : Site)
    (hs : nearFactor m * V l ≤ V (L*l) / 2)
    (hc : ∀ z : Site, W (fun s => count (cube z l ∩ box R) s ^ 2) ≤
      localConstant m K * (((l : ℝ) / R)^3 * Y) * V l) :
    nearFactor m * (∑ i : Fin 3 → Fin L,
      W (fun s => count (cube (child o l i) l ∩ box R) s ^ 2)) ≤
      localConstant m K * ((((L*l : ℕ) : ℝ) / R)^3 * Y) * V (L*l) / 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun (i : Fin 3 → Fin L) _ => hc (child o l i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (nearFactor_nonneg m)).trans ?_
  have hp := localConstant_pos m hK
  rw [Nat.cast_mul]
  have hb := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ localConstant m K * (((L : ℝ) * l / R)^3 * Y) by positivity)
  rw [mul_div_assoc (L : ℝ) (l : ℝ) (R : ℝ)] at hb ⊢
  linarith only [hb]

/-- On a unit cube there is at most one marked site, even after the
restriction to the magnetic window. -/
theorem count_one_sq (o : Site) (R : ℕ) :
    (fun s => count (cube o 1 ∩ box R) s ^ 2) = count (cube o 1 ∩ box R) := by
  funext s
  rw [cube_one]
  by_cases h : o ∈ box R <;> by_cases h' : o ∈ s.marks <;>
    simp [count, h, h', Finset.inter_comm]

/-- Uniform square-moment bound on all L-adic subcubes. No independent
choice of marks or change of functional is made on passing to a child. -/
theorem cube_moment (hm : 3 ≤ m) (hL : 2 ≤ L) (hY : 0 < Y) (hK : 0 < K)
    (hV : ∀ r : ℕ, 1 ≤ r → r ≤ R → 1 ≤ V r)
    (hstep : ∀ l : ℕ, 1 ≤ l → L*l ≤ R → nearFactor m * V l ≤ V (L*l) / 2)
    (hfirst : ∀ o : Site, ∀ r : ℕ, 1 ≤ r → r ≤ R →
      W (count (cube o r ∩ box R)) ≤ K * ((r : ℝ) / R)^3 * Y)
    (hchain : ∀ o : Site, ∀ l : ℕ, 1 ≤ l → L*l ≤ R →
      W (tuples (cube o (L*l) ∩ box R) m l) ≤
        K * (((L*l : ℕ) : ℝ) / R)^3 * Y * V (L*l)^(m-1))
    (hrec : ∀ o : Site, ∀ l : ℕ, 1 ≤ l → L*l ≤ R →
      W (fun s => count (cube o (L*l) ∩ box R) s ^ 2) ≤
        nearFactor m * (∑ i : Fin 3 → Fin L,
          W (fun s => count (cube (child o l i) l ∩ box R) s ^ 2)) +
        V (L*l) * W (count (cube o (L*l) ∩ box R)) +
        (tupleFactor m / V (L*l)^(m-2)) * W (tuples (cube o (L*l) ∩ box R) m l))
    (n : ℕ) (hn : L^n ≤ R) (o : Site) :
    W (fun s => count (cube o (L^n) ∩ box R) s ^ 2) ≤
      localConstant m K * ((((L^n : ℕ) : ℝ) / R)^3 * Y) * V (L^n) := by
  induction n generalizing o with
  | zero =>
    rw [pow_zero] at hn ⊢
    rw [count_one_sq]
    have he : K ≤ localConstant m K := by
      unfold localConstant
      linarith only [hK, mul_nonneg (tupleFactor_nonneg m) hK.le]
    have hp := localConstant_pos m hK
    refine (hfirst o 1 le_rfl hn).trans ?_
    rw [mul_assoc K]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (hV 1 le_rfl hn))
  | succ n ih =>
    rw [pow_succ'] at hn ⊢
    have hl : 1 ≤ L ^ n := Nat.one_le_pow n L (by omega)
    have hll : L^n ≤ L * L^n := Nat.le_mul_of_pos_left _ (by omega)
    have hv := hV (L * L^n) (hl.trans hll) hn
    refine (hrec o _ hl hn).trans (combine hm (zero_lt_one.trans_le hv)
      (child_bound hK hY o (hstep _ hl hn) (ih (hll.trans hn))) ?_ ?_)
    · rw [← mul_assoc]
      exact hfirst o _ (hl.trans hll) hn
    · rw [← mul_assoc K]
      exact hchain o _ hl hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion
end
