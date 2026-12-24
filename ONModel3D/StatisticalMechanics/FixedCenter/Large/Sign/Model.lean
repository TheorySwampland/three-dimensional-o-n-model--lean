module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Potential

/-! The polynomial action attached to a model and to polynomial potentials, with
its symmetric table of hidden couplings, uniform-phase-diagram/center/sign.md,
lines 3–12 and 97–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_mul ev_X ev_add ev_sum ev_C)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a : Fin N}

namespace Model

variable (M : Model I E a)

omit [DecidableEq I] in
theorem coupling_nonneg (e : E) : 0 ≤ M.coupling e := (norm_nonneg _).trans (M.norm_matrix_le e)

/-- The symmetric table of hidden couplings. -/
def table (i j : I) : ℝ :=
  ∑ e, ((if M.source e = i ∧ M.target e = j then M.coupling e else 0) +
    if M.target e = i ∧ M.source e = j then M.coupling e else 0)

theorem table_nonneg (i j : I) : 0 ≤ M.table i j :=
  Finset.sum_nonneg fun e _ => add_nonneg (by split_ifs; exacts [M.coupling_nonneg e, le_rfl])
    (by split_ifs; exacts [M.coupling_nonneg e, le_rfl])

theorem table_symm (i j : I) : M.table i j = M.table j i := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_comm]
  simp only [and_comm]

theorem table_self (i : I) : M.table i i = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have h := M.loopless e
  rw [ite_eq_right fun h1 => h (h1.1.trans h1.2.symm), ite_eq_right fun h1 =>
    h (h1.2.trans h1.1.symm), add_zero]

theorem sum_table (f : I → I → ℝ) : ∑ i, ∑ j, M.table i j * f i j =
    ∑ e, M.coupling e * (f (M.source e) (M.target e) + f (M.target e) (M.source e)) := by
  have h (e : E) : ∑ i, ∑ j, ((if M.source e = i ∧ M.target e = j then M.coupling e else 0) +
      if M.target e = i ∧ M.source e = j then M.coupling e else 0) * f i j =
        M.coupling e * (f (M.source e) (M.target e) + f (M.target e) (M.source e)) := by
    have h1 (m n : I) : ∑ i, ∑ j, (if m = i ∧ n = j then M.coupling e else 0) * f i j =
        M.coupling e * f m n := by
      rw [Finset.sum_eq_single m, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · exact fun h => (h (Finset.mem_univ n)).elim
      · intro i _ hi
        simp [hi.symm]
      · exact fun h => (h (Finset.mem_univ m)).elim
    simp only [add_mul, Finset.sum_add_distrib, h1]
    ring
  simp only [table, Finset.sum_mul, ← h]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sum_table_row (i : I) : ∑ j, M.table i j = M.degree i := by
  simp only [table, degree]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := M.loopless e
  rw [Finset.sum_add_distrib]
  by_cases h1 : M.source e = i
  · have h2 : M.target e ≠ i := fun h2 => h (h1.trans h2.symm)
    simp [h1, h2]
  · by_cases h2 : M.target e = i
    · simp [h1, h2]
    · simp [h1, h2]

theorem energy_table (y : I → ℝ) :
    energy M.table y = ∑ e, M.coupling e * (y (M.source e) * y (M.target e)) := by
  rw [energy, M.sum_table fun i j => y i * y j, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The visible action with polynomial potentials. -/
def poly (P : I → MvPolynomial {k : Fin N // k ≠ a} ℝ) : Poly I N :=
  ∑ e, bilinear a (M.source e) (M.target e) (M.matrix e) + ∑ i, site a i (P i)

omit [DecidableEq I] in
theorem poly_visible (P : I → MvPolynomial {k : Fin N // k ≠ a} ℝ) :
    M.poly P ∈ visible I a a :=
  add_mem (sum_mem fun _ _ => bilinear_visible _ _ _) (sum_mem fun _ _ => site_visible _ _)

theorem ev_poly (P : I → MvPolynomial {k : Fin N // k ≠ a} ℝ) (σ : I → Spin N) :
    ev (hiddenPoly a M.table + M.poly P) σ =
      ∑ e, (⟪view a (σ (M.source e)), M.matrix e (view a (σ (M.target e)))⟫_ℝ +
        M.coupling e * ((σ (M.source e)).val a * (σ (M.target e)).val a)) +
      ∑ i, value (P i) (view a (σ i)) := by
  simp only [poly, ev_add, ev_sum, ev_hiddenPoly, M.energy_table, ev_bilinear, ev_site,
    Finset.sum_add_distrib, hidden]
  ring

/-- Matrix couplings of small norm and nearly concave potentials. -/
theorem curved_poly (P : I → MvPolynomial {k : Fin N // k ≠ a} ℝ) {κ : ℝ}
    (hP : ∀ i, ∀ z ∈ Metric.closedBall (0 : View a) 1, ∀ d : {k : Fin N // k ≠ a} → ℝ,
      ∑ k, ∑ l, d k * d l * value (pderiv l (pderiv k (P i))) z ≤ κ * ∑ k, d k ^ 2) :
    Curved a M.table (M.poly P) κ := by
  intro Q hQ hQs d σ
  let w (i : I) : View a := WithLp.toLp 2 fun k => d i k.val
  have hw (i : I) : ∑ k ∈ outside a a, d i k * d i k = ‖w i‖ ^ 2 := by
    rw [sum_visible (a := a) fun k => d i k * d i k, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have h1 : ∑ i, ∑ k ∈ outside a a, ∑ j, Q i j * (d i k * ∑ l ∈ outside a a, d j l *
      ev (pderiv (i, k) (pderiv (j, l) (M.poly P))) σ) = hess a Q d σ (M.poly P) := rfl
  have h2 (e : E) : hess a Q d σ (bilinear a (M.source e) (M.target e) (M.matrix e)) =
      2 * Q (M.source e) (M.target e) * ⟪w (M.source e), M.matrix e (w (M.target e))⟫_ℝ := by
    rw [bilinear, hess_sum, inner_matrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hess_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hess_C_mul, hess_X hQs _ _ (mem_outside.mpr ⟨k.2, k.2⟩) (mem_outside.mpr ⟨l.2, l.2⟩)]
    ring
  have h3 (e : E) : hess a Q d σ (bilinear a (M.source e) (M.target e) (M.matrix e)) ≤
      M.coupling e * (Q (M.source e) (M.target e) * ‖w (M.target e)‖ ^ 2 +
        Q (M.target e) (M.source e) * ‖w (M.source e)‖ ^ 2) := by
    rw [h2, hQs (M.target e) (M.source e)]
    have h4 : ⟪w (M.source e), M.matrix e (w (M.target e))⟫_ℝ ≤
        M.coupling e * (‖w (M.source e)‖ * ‖w (M.target e)‖) := by
      refine (real_inner_le_norm _ _).trans ?_
      have h5 := (M.matrix e).le_opNorm (w (M.target e))
      have h6 := mul_le_mul_of_nonneg_right (M.norm_matrix_le e) (norm_nonneg (w (M.target e)))
      have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) (norm_nonneg (w (M.source e)))
      linarith only [h7]
    have h5 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg two_pos.le (hQ (M.source e) (M.target e)))
    have h6 := mul_nonneg (mul_nonneg (hQ (M.source e) (M.target e)) (M.coupling_nonneg e))
      (sq_nonneg (‖w (M.source e)‖ - ‖w (M.target e)‖))
    linarith only [h5, h6]
  have h4 (i : I) : hess a Q d σ (site a i (P i)) ≤ κ * (Q i i * ‖w i‖ ^ 2) := by
    rw [hess_site]
    have h5 := hP i (view a (σ i)) (by
      rw [mem_closedBall_zero_iff]
      have h6 : ‖view a (σ i)‖ ^ 2 ≤ 1 := by
        have h7 : ∑ k, (σ i).val k ^ 2 = 1 := by
          have := EuclideanSpace.real_norm_sq_eq (σ i).val
          rw [norm_eq_of_mem_sphere, one_pow] at this
          exact this.symm
        rw [sum_outside (a := a), sum_visible] at h7
        rw [EuclideanSpace.real_norm_sq_eq]
        change ∑ k : {k : Fin N // k ≠ a}, (σ i).val k.val ^ 2 ≤ 1
        linarith only [h7, sq_nonneg ((σ i).val a)]
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp h6) fun k => d i k.val
    have h6 : ∑ k : {k : Fin N // k ≠ a}, d i k.val ^ 2 = ‖w i‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [h6] at h5
    have h7 : ∑ k : {k : Fin N // k ≠ a}, ∑ l : {k : Fin N // k ≠ a},
        d i k.val * d i l.val * value (pderiv k (pderiv l (P i))) (view a (σ i)) =
          ∑ k : {k : Fin N // k ≠ a}, ∑ l : {k : Fin N // k ≠ a},
            d i k.val * d i l.val * value (pderiv l (pderiv k (P i))) (view a (σ i)) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [pderiv_comm]
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left h5 (hQ i i)
    linarith only [h8]
  have h5 : ∑ i, ∑ k ∈ outside a a, (∑ j, M.table j i * (Q i j * (d i k * d i k)) +
      κ * (Q i i * (d i k * d i k))) =
        ∑ e, M.coupling e * (Q (M.source e) (M.target e) * ‖w (M.target e)‖ ^ 2 +
          Q (M.target e) (M.source e) * ‖w (M.source e)‖ ^ 2) +
            ∑ i, κ * (Q i i * ‖w i‖ ^ 2) := by
    rw [← M.sum_table fun j i => Q j i * ‖w i‖ ^ 2, Finset.sum_comm (f := fun j i =>
      M.table j i * (Q j i * ‖w i‖ ^ 2)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← hw]
    simp only [← Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by rw [hQs i j])
  rw [h1, h5, poly, hess_add, hess_sum, hess_sum]
  exact add_le_add (Finset.sum_le_sum fun e _ => h3 e) (Finset.sum_le_sum fun i _ => h4 i)

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
