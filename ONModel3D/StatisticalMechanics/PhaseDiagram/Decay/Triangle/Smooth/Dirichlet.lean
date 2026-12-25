module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The Dirichlet kernel as a polynomial of the symbol of the lattice Laplacian,
plateau/border.md. Its fourth power is one at zero and decays like the square of the
resolvent at the scale of its degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth

open Polynomial Real

/-- The sum of the waves up to the frequency `n`. -/
def comb (n : ℕ) (θ : ℝ) : ℝ := 1 + 2 * ∑ j ∈ Finset.range n, cos ((j + 1 : ℕ) * θ)

theorem comb_mul_sin (n : ℕ) (θ : ℝ) :
    comb n (2 * θ) * sin θ = sin ((2 * n + 1) * θ) := by
  induction n with
  | zero => simp [comb]
  | succ n h =>
    rw [comb, Finset.sum_range_succ]
    rw [comb] at h
    have h1 : sin ((2 * (n + 1 : ℕ) + 1) * θ) - sin ((2 * n + 1) * θ) =
        2 * cos ((n + 1 : ℕ) * (2 * θ)) * sin θ := by
      rw [sin_sub_sin]
      push_cast
      rw [show ((2 * ((n : ℝ) + 1) + 1) * θ - (2 * n + 1) * θ) / 2 = θ by ring,
        show ((2 * ((n : ℝ) + 1) + 1) * θ + (2 * n + 1) * θ) / 2 = (n + 1) * (2 * θ) by ring]
      ring
    linear_combination h - h1

theorem abs_comb_le (n : ℕ) (θ : ℝ) : |comb n θ| ≤ 2 * n + 1 := by
  have h : |∑ j ∈ Finset.range n, cos ((j + 1 : ℕ) * θ)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => abs_cos_le_one _).trans_eq ?_)
    simp
  rw [comb]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_two]
  linarith

theorem abs_sin_mul_le (n : ℕ) (θ : ℝ) : |sin (n * θ)| ≤ n * |sin θ| := by
  induction n with
  | zero => simp
  | succ n h =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem one_sub_cos (θ : ℝ) : 1 - cos (2 * θ) = 2 * sin θ ^ 2 := by
  rw [cos_two_mul, sin_sq]
  ring

theorem one_sub_cos_mul_le (n : ℕ) (θ : ℝ) :
    1 - cos (n * (2 * θ)) ≤ n ^ 2 * (1 - cos (2 * θ)) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_mul_le n θ) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  rw [show (n : ℝ) * (2 * θ) = 2 * (n * θ) by ring, one_sub_cos, one_sub_cos]
  linarith

theorem sub_comb_le (n : ℕ) (θ : ℝ) :
    (2 * n + 1) - comb n (2 * θ) ≤ (2 * n + 1) ^ 3 * (1 - cos (2 * θ)) := by
  have hc : 0 ≤ 1 - cos (2 * θ) := by linarith [cos_le_one (2 * θ)]
  have h : ∑ j ∈ Finset.range n, (1 - cos ((j + 1 : ℕ) * (2 * θ))) ≤
      n * (n ^ 2 * (1 - cos (2 * θ))) := by
    refine (Finset.sum_le_card_nsmul _ _ ((n : ℝ) ^ 2 * (1 - cos (2 * θ))) fun j hj => (one_sub_cos_mul_le (j + 1) θ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) hc)).trans_eq ?_
    · exact_mod_cast Finset.mem_range.mp hj
    · rw [Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 2 * (n * (n ^ 2 * (1 - cos (2 * θ)))) ≤ (2 * n + 1) ^ 3 * (1 - cos (2 * θ)) := by
    rw [show 2 * (n * (n ^ 2 * (1 - cos (2 * θ)))) = 2 * (n : ℝ) ^ 3 * (1 - cos (2 * θ)) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  rw [comb]
  linarith

/-- The normalized kernel as a polynomial of the symbol. -/
def dirichlet (n : ℕ) : ℝ[X] := C (2 * n + 1 : ℝ)⁻¹ *
  (1 + 2 * ∑ j ∈ Finset.range n, (Chebyshev.T ℝ (j + 1 : ℕ)).comp (1 - C (1 / 6) * X))

theorem dirichlet_eval (n : ℕ) (θ : ℝ) :
    (dirichlet n).eval (6 * (1 - cos θ)) = comb n θ / (2 * n + 1) := by
  have h : (1 - C (1 / 6) * X : ℝ[X]).eval (6 * (1 - cos θ)) = cos θ := by
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring
  have ht (j : ℕ) : (Chebyshev.T ℝ (j + 1 : ℕ)).eval (cos θ) = cos ((j + 1 : ℕ) * θ) := by
    rw [Chebyshev.T_real_cos]
    push_cast
    rfl
  simp only [dirichlet, eval_mul, eval_C, eval_add, eval_one, eval_ofNat, eval_finsetSum,
    eval_comp, h, ht, comb]
  rw [div_eq_inv_mul]

theorem dirichlet_degree (n : ℕ) : (dirichlet n).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
  refine natDegree_mul_le.trans ?_
  rw [natDegree_ofNat, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine natDegree_comp_le.trans ?_
  have h1 : (1 - C (1 / 6) * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have := Finset.mem_range.mp hj
  nlinarith

/-- The two bounds of the normalized kernel. -/
theorem dirichlet_bound (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 12) :
    |(dirichlet n).eval t| ≤ 1 ∧ (dirichlet n).eval t ^ 2 * ((2 * n + 1) ^ 2 * t) ≤ 12 ∧
      1 - (dirichlet n).eval t ≤ (2 * n + 1) ^ 2 * t / 6 := by
  have hm : (0 : ℝ) < 2 * n + 1 := by positivity
  obtain ⟨θ, rfl⟩ : ∃ θ, t = 6 * (1 - cos (2 * θ)) :=
    ⟨arccos (1 - t / 6) / 2, by
      rw [mul_div_cancel₀ _ two_ne_zero, cos_arccos (by linarith) (by linarith)]
      ring⟩
  rw [dirichlet_eval]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact abs_comb_le n _
  · have h := comb_mul_sin n θ
    have hs : (comb n (2 * θ) * sin θ) ^ 2 ≤ 1 := by
      rw [h]
      exact sin_sq_le_one _
    rw [one_sub_cos]
    calc _ = 12 * (comb n (2 * θ) * sin θ) ^ 2 := by
          field_simp
          ring
      _ ≤ 12 := by linarith
  · have h := sub_comb_le n θ
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hm]
    linear_combination h

/-- A bounded factor removes the origin. -/
theorem quotient_le {g : ℝ[X]} {A B : ℝ}
    (h : ∀ t, 0 < t → t < 12 → |g.eval t| * (1 + A * t) ≤ B) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 12) :
    |g.eval t| * (1 + A * t) ≤ B := by
  have hc : IsClosed {t : ℝ | |g.eval t| * (1 + A * t) ≤ B} :=
    isClosed_le (g.continuous.abs.mul (by fun_prop)) continuous_const
  have hs : Set.Ioo (0 : ℝ) 12 ⊆ {t : ℝ | |g.eval t| * (1 + A * t) ≤ B} := fun t ht =>
    h t ht.1 ht.2
  have := closure_minimal hs hc
  rw [closure_Ioo (by norm_num)] at this
  exact this ⟨h0, h1⟩

/-- The fourth power of the normalized kernel and its difference quotient at zero. -/
theorem exists_pair (n : ℕ) : ∃ q g : ℝ[X], q.natDegree ≤ 4 * n ∧ g.natDegree ≤ 4 * n ∧
    X * g = 1 - q ∧ ∀ t, 0 ≤ t → t ≤ 12 →
      |q.eval t| ≤ 169 * ((1 + (2 * n + 1) ^ 2 * t) ^ 2)⁻¹ ∧
      g.eval t ^ 2 ≤ 4 * (2 * n + 1) ^ 4 * ((1 + (2 * n + 1) ^ 2 * t) ^ 2)⁻¹ := by
  let q := dirichlet n ^ 4
  have hq : q.natDegree ≤ 4 * n :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 4 (dirichlet_degree n))
  have h1 : (dirichlet n).eval 0 = 1 := by
    have h := dirichlet_eval n 0
    have hm : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have hc : comb n 0 = 2 * n + 1 := by
      simp [comb]
      ring
    rwa [cos_zero, sub_self, mul_zero, hc, div_self hm] at h
  have h0 : (1 - q).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, eval_pow, h1]
    norm_num
  have hg : X * (1 - q).divX = 1 - q := by
    have := divX_mul_X_add (1 - q)
    rwa [h0, C_0, add_zero, mul_comm] at this
  have hd : (1 - q).divX.natDegree ≤ 4 * n := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have : (1 - q).natDegree ≤ 4 * n := (natDegree_sub_le _ _).trans (max_le (by simp) hq)
    omega
  refine ⟨q, (1 - q).divX, hq, hd, hg, fun t ht0 ht1 => ⟨?_, ?_⟩⟩
  · obtain ⟨b1, b2, -⟩ := dirichlet_bound n ht0 ht1
    have hs : 0 ≤ (2 * n + 1 : ℝ) ^ 2 * t := by positivity
    rw [eval_pow, abs_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have b3 := (sq_le_one_iff_abs_le_one _).mpr b1
    have h := pow_le_pow_left₀ (by positivity) (show (dirichlet n).eval t ^ 2 *
      (1 + (2 * n + 1) ^ 2 * t) ≤ 13 by linarith) 2
    linarith
  · have h := quotient_le (g := (1 - q).divX) (A := (2 * n + 1) ^ 2) (B := 2 * (2 * n + 1) ^ 2)
      (fun t h2 h3 => ?_) ht0 ht1
    · have hs : 0 ≤ (2 * n + 1 : ℝ) ^ 2 * t := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) h 2
      rw [mul_pow, sq_abs] at this
      linarith
    · obtain ⟨b1, -, b2⟩ := dirichlet_bound n h2.le h3.le
      have he : t * (1 - q).divX.eval t = 1 - (dirichlet n).eval t ^ 4 := by
        have := congrArg (eval t) hg
        simpa [q] using this
      have hs : 0 ≤ (2 * n + 1 : ℝ) ^ 2 * t := by positivity
      set d := (dirichlet n).eval t
      set s := (2 * n + 1 : ℝ) ^ 2 * t with hsd
      have b3 := (sq_le_one_iff_abs_le_one d).mpr b1
      have b4 := abs_le.mp b1
      have b5 : 0 ≤ 1 - d ^ 4 := by nlinarith [sq_nonneg d]
      have b6 : 1 - d ^ 4 ≤ 1 := by nlinarith [sq_nonneg (d ^ 2)]
      have b7 : 1 - d ^ 4 ≤ s := by
        have : (1 + d) * (1 + d ^ 2) ≤ 2 * 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - d by linarith)]
      have b8 : (1 - d ^ 4) * (1 + s) ≤ 2 * s := by
        rcases le_total s 1 with hs1 | hs1
        · nlinarith
        · nlinarith
      refine le_of_mul_le_mul_left ?_ h2
      calc t * (|(1 - q).divX.eval t| * (1 + s)) = |t * (1 - q).divX.eval t| * (1 + s) := by
            rw [abs_mul, abs_of_pos h2, mul_assoc]
        _ ≤ 2 * s := by rwa [he, abs_of_nonneg b5]
        _ = t * (2 * (2 * n + 1) ^ 2) := by rw [hsd]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth
end
