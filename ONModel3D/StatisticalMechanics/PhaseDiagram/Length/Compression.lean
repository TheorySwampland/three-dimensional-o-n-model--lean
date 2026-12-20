module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-! Compression of multiplication by the coordinate, sphere.md, line 82.
The Lagrange polynomials at the distinct roots are normalized versions
of P / (X - u). Orthogonality kills the multiple of P left after matching
the values of the quadratic form at the roots. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Polynomial

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : Polynomial ℝ}

private theorem integrable_eval (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1) (R : Polynomial ℝ) :
    Integrable (fun x => R.eval x) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact R.continuous.continuousOn.integrableOn_compact isCompact_Icc

private theorem dvd_of_zero_at_roots (hne : P ≠ 0) (hr : P.roots.toFinset.card = P.natDegree)
    {R : Polynomial ℝ} (he : ∀ u ∈ P.roots.toFinset, R.eval u = 0) : P ∣ R := by
  apply EuclideanDomain.mod_eq_zero.mp
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero P.roots.toFinset ?_ ?_
  · rw [hr, ← degree_eq_natDegree hne]
    exact degree_mod_lt _ hne
  · intro u hu
    have hp : P.eval u = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
    rw [eval_mod_eq_self_of_root hp, he u hu]

/-- The normalized basis vector at u is a nonzero multiple of P / (X - u). -/
theorem basis_eq_mul_root_quotient (hne : P ≠ 0) (hr : P.roots.toFinset.card = P.natDegree)
    {u : ℝ} (hu : u ∈ P.roots) :
    ∃ a : ℝ, a ≠ 0 ∧ Lagrange.basis P.roots.toFinset id u = C a * (P / (X - C u)) := by
  let L := Lagrange.basis P.roots.toFinset id u
  have hm : u ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hu
  have hn : L ≠ 0 := Lagrange.basis_ne_zero (Set.injOn_id _) hm
  have hv : P ∣ (X - C u) * L := by
    refine dvd_of_zero_at_roots hne hr fun v h => ?_
    rw [eval_mul, eval_sub, eval_X, eval_C]
    by_cases h' : u = v
    · rw [h', sub_self, zero_mul]
    · rw [show L.eval v = 0 from Lagrange.eval_basis_of_ne (v := id) h' h, mul_zero]
  obtain ⟨D, hD⟩ := hv
  have hd : D ≠ 0 := right_ne_zero_of_mul
    (hD ▸ (mul_ne_zero (X_sub_C_ne_zero u) hn) : P * D ≠ 0)
  have hdeg : D.natDegree = 0 := by
    have hh := congrArg natDegree hD
    rw [natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_mul hne hd, natDegree_X_sub_C,
      show L.natDegree = P.roots.toFinset.card - 1 from
        Lagrange.natDegree_basis (Set.injOn_id _) hm, hr] at hh
    have := Finset.card_pos.mpr ⟨u, hm⟩
    omega
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hdeg
  refine ⟨a, fun h => hd (by rw [h, map_zero]), ?_⟩
  apply mul_left_cancel₀ (X_sub_C_ne_zero u)
  refine hD.trans ?_
  rw [mul_left_comm, EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero _)
    (dvd_iff_isRoot.mpr (isRoot_of_mem_roots hu)), mul_comm]

/-- Values at the roots determine the integral through degree 2n − 1. -/
theorem integral_eval_eq_of_roots_eq (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1)
    (hne : P ≠ 0) (hr : P.roots.toFinset.card = P.natDegree)
    (ho : ∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree →
      (∫ x, P.eval x * Q.eval x ∂μ) = 0)
    {A B : Polynomial ℝ} (hA : A.natDegree < 2 * P.natDegree)
    (hB : B.natDegree < 2 * P.natDegree) (he : ∀ u ∈ P.roots.toFinset, A.eval u = B.eval u) :
    (∫ x, A.eval x ∂μ) = ∫ x, B.eval x ∂μ := by
  have hm : P ∣ A - B := dvd_of_zero_at_roots hne hr fun u hu => by
    rw [eval_sub, he u hu, sub_self]
  obtain ⟨D, hD⟩ := hm
  have hd : D.natDegree < P.natDegree := by
    have hh := (natDegree_sub_le A B).trans_lt (max_lt hA hB)
    by_cases hz : D = 0
    · rw [hz, natDegree_zero]
      omega
    rw [hD, natDegree_mul hne hz] at hh
    omega
  apply sub_eq_zero.mp
  rw [← integral_sub (integrable_eval hs A) (integrable_eval hs B)]
  simp only [← eval_sub, hD, eval_mul]
  exact ho D hd

private theorem eval_sum_basis_sq (S : Finset ℝ) (a : ℝ → ℝ) {u : ℝ} (hu : u ∈ S) :
    (∑ v ∈ S, C (a v) * (Lagrange.basis S id v) ^ 2).eval u = a u := by
  rw [eval_finsetSum, Finset.sum_eq_single_of_mem u hu]
  · have he : (Lagrange.basis S id u).eval u = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) hu
    rw [eval_mul, eval_pow, eval_C, he, one_pow, mul_one]
  · intro v _ hv
    have he : (Lagrange.basis S id v).eval u = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hv hu
    rw [eval_mul, eval_pow, he]
    simp

/-- The shifted quadratic form is diagonal in the Lagrange basis. -/
theorem integral_shift_sq_expansion (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1)
    (hne : P ≠ 0) (hr : P.roots.toFinset.card = P.natDegree)
    (ho : ∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree →
      (∫ x, P.eval x * Q.eval x ∂μ) = 0)
    (c : ℝ) {Q : Polynomial ℝ} (hQ : Q.natDegree < P.natDegree) :
    (∫ x, (x - c) * (Q.eval x) ^ 2 ∂μ) =
      ∑ u ∈ P.roots.toFinset, (u - c) * (Q.eval u) ^ 2 *
        ∫ x, ((Lagrange.basis P.roots.toFinset id u).eval x) ^ 2 ∂μ := by
  let S := P.roots.toFinset
  let a (u : ℝ) := (u - c) * (Q.eval u) ^ 2
  let R (u : ℝ) := C (a u) * (Lagrange.basis S id u) ^ 2
  have ha : ((X - C c) * Q ^ 2).natDegree < 2 * P.natDegree := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_sub_C, natDegree_pow]
    omega
  have hb : (∑ u ∈ S, R u).natDegree < 2 * P.natDegree := by
    refine (natDegree_sum_le_of_forall_le S R (n := 2 * (P.natDegree - 1)) ?_).trans_lt (by omega)
    intro u hu
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, Lagrange.natDegree_basis (Set.injOn_id _) hu,
      show S.card = P.natDegree from hr]
  have he (u : ℝ) (hu : u ∈ S) : ((X - C c) * Q ^ 2).eval u = (∑ v ∈ S, R v).eval u := by
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact (eval_sum_basis_sq S a hu).symm
  have h := integral_eval_eq_of_roots_eq hs hne hr ho ha hb he
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_finsetSum] at h
  rw [h, integral_finsetSum _ (fun u _ => integrable_eval hs (R u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [R, eval_mul, eval_C, eval_pow, integral_const_mul, S, a]

theorem integral_shift_sq_nonpos (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1)
    (hne : P ≠ 0) (hr : P.roots.toFinset.card = P.natDegree)
    (ho : ∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree →
      (∫ x, P.eval x * Q.eval x ∂μ) = 0)
    (c : ℝ) {Q : Polynomial ℝ} (hQ : Q.natDegree < P.natDegree)
    (hz : ∀ u ∈ P.roots, c < u → Q.eval u = 0) :
    (∫ x, (x - c) * (Q.eval x) ^ 2 ∂μ) ≤ 0 := by
  rw [integral_shift_sq_expansion hs hne hr ho c hQ]
  refine Finset.sum_nonpos fun u hu => ?_
  rcases le_or_gt u c with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)
  · simp [hz u (Multiset.mem_toFinset.mp hu) h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
