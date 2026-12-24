module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Polynomial
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Polynomials which do not read the hidden plane, center-kernel/projection.md,
lines 1–40. Rotations keep the total degree, and the rotation of a hidden
axis into a visible one acts as a multiple of the visible derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial
open scoped BigOperators

variable {I : Type*} {N : ℕ+} {a b j : Fin N} {r : I → ℝ}

/-- Polynomials whose derivatives along the two hidden axes vanish. -/
def visible (I : Type*) (a b : Fin N) : Subalgebra ℝ (Poly I N) where
  carrier := {p | ∀ i : I, pderiv (i, a) p = 0 ∧ pderiv (i, b) p = 0}
  mul_mem' {p q} hp hq i := by
    simp only [Derivation.leibniz, (hp i).1, (hp i).2, (hq i).1, (hq i).2, smul_zero, add_zero,
      and_self]
  add_mem' {p q} hp hq i := by
    simp only [map_add, (hp i).1, (hp i).2, (hq i).1, (hq i).2, add_zero, and_self]
  algebraMap_mem' c i := ⟨(pderiv (R := ℝ) (i, a)).map_algebraMap c,
    (pderiv (R := ℝ) (i, b)).map_algebraMap c⟩

theorem mem_visible {p : Poly I N} :
    p ∈ visible I a b ↔ ∀ i : I, pderiv (i, a) p = 0 ∧ pderiv (i, b) p = 0 := Iff.rfl

theorem visible_pderiv {p : Poly I N} (hp : p ∈ visible I a b) (x : I × Fin N) :
    pderiv x p ∈ visible I a b := fun i =>
  ⟨by rw [pderiv_comm, (hp i).1, map_zero], by rw [pderiv_comm, (hp i).2, map_zero]⟩

theorem visible_X {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) (i : I) :
    (X (i, k) : Poly I N) ∈ visible I a b := fun i' => by
  classical
  refine ⟨?_, ?_⟩
  · rw [pderiv_X, Pi.single_eq_of_ne]
    exact fun h => ha (Prod.ext_iff.mp h).2
  · rw [pderiv_X, Pi.single_eq_of_ne]
    exact fun h => hb (Prod.ext_iff.mp h).2

variable [Fintype I]

/-- Coordinate formula for the rotation. -/
theorem rot_eq [DecidableEq I] (haj : a ≠ j) (r : I → ℝ) (p : Poly I N) :
    rot a j r p = ∑ i, C (r i) * (X (i, a) * pderiv (i, j) p - X (i, j) * pderiv (i, a) p) := by
  let D : Derivation ℝ (Poly I N) (Poly I N) :=
    ∑ i, (C (r i) : Poly I N) • ((X (i, a) : Poly I N) • pderiv (i, j) -
      (X (i, j) : Poly I N) • pderiv (i, a))
  have hD (q : Poly I N) : D q =
      ∑ i, C (r i) * (X (i, a) * pderiv (i, j) q - X (i, j) * pderiv (i, a) q) := by
    simp only [D, ← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  rw [← hD]
  refine DFunLike.congr_fun (MvPolynomial.derivation_ext fun x => ?_) p
  obtain ⟨i, k⟩ := x
  rw [hD]
  have he (i' : I) (l : Fin N) : pderiv (i', l) (X (i, k) : Poly I N) =
      if i' = i ∧ l = k then 1 else 0 := by
    rw [pderiv_X, Pi.single_apply]
    simp only [Prod.mk.injEq, eq_comm]
  simp only [he]
  rw [Finset.sum_eq_single i (fun i' _ h => by simp [h]) (fun h => (h (Finset.mem_univ i)).elim)]
  by_cases hj : k = j
  · subst hj
    simp [rot_X_target, haj]
  by_cases ha : k = a
  · subst ha
    simp [rot_X_source haj, haj.symm]
  · simp [rot_X_other hj ha, Ne.symm hj, Ne.symm ha]

theorem rot_single [DecidableEq I] (haj : a ≠ j) (i : I) (p : Poly I N) :
    rot a j (Pi.single i 1) p = X (i, a) * pderiv (i, j) p - X (i, j) * pderiv (i, a) p := by
  rw [rot_eq haj, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro i' _ h
    rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem rot_visible [DecidableEq I] (haj : a ≠ j) (i : I) {p : Poly I N}
    (hp : pderiv (i, a) p = 0) :
    rot a j (Pi.single i 1) p = X (i, a) * pderiv (i, j) p := by
  rw [rot_single haj, hp, mul_zero, sub_zero]

theorem rot_hidden (hab : a ≠ b) (r : I → ℝ) {p : Poly I N} (hp : p ∈ visible I a b) :
    rot a b r p = 0 := by
  classical
  simp only [rot_eq hab, (hp _).1, (hp _).2, mul_zero, sub_zero, Finset.sum_const_zero]

omit [Fintype I] in
theorem totalDegree_map_le {k : ℕ} (L : Poly I N →ₗ[ℝ] Poly I N)
    (hL : ∀ (s : I × Fin N →₀ ℕ) (c : ℝ),
      (L (monomial s c)).totalDegree ≤ (s.sum fun _ e => e) - k) (p : Poly I N) :
    (L p).totalDegree ≤ p.totalDegree - k := by
  conv_lhs => rw [← support_sum_monomial_coeff p, map_sum]
  exact totalDegree_finsetSum_le fun s hs =>
    (hL s _).trans (Nat.sub_le_sub_right (le_totalDegree hs) k)

omit [Fintype I] in
theorem sum_tsub_single {s : I × Fin N →₀ ℕ} {x : I × Fin N} (hx : s x ≠ 0) :
    ((s - Finsupp.single x 1).sum fun _ e => e) = (s.sum fun _ e => e) - 1 := by
  have hs : s - Finsupp.single x 1 + Finsupp.single x 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hx))
  conv_rhs => rw [← hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Nat.add_sub_cancel]

omit [Fintype I] in
theorem totalDegree_pderiv_le (x : I × Fin N) (p : Poly I N) :
    (pderiv x p).totalDegree ≤ p.totalDegree - 1 := by
  refine totalDegree_map_le (pderiv x).toLinearMap (fun s c => ?_) p
  change (pderiv x (monomial s c)).totalDegree ≤ _
  rw [pderiv_monomial]
  by_cases hx : s x = 0
  · simp [hx]
  · exact (totalDegree_monomial_le _ _).trans_eq (sum_tsub_single hx)

omit [Fintype I] in
theorem totalDegree_X_mul_pderiv_le (x y : I × Fin N) (p : Poly I N) :
    (X y * pderiv x p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_map_le (k := 0)
    ((LinearMap.mulLeft ℝ (X y : Poly I N)).comp (pderiv x).toLinearMap) (fun s c => ?_) p
  change (X y * pderiv x (monomial s c)).totalDegree ≤ _
  rw [pderiv_monomial]
  by_cases hx : s x = 0
  · simp [hx]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  refine (Nat.add_le_add_left ((totalDegree_monomial_le _ _).trans_eq (sum_tsub_single hx)) 1).trans
    ?_
  have h1 : 1 ≤ s.sum fun _ e => e :=
    (Nat.one_le_iff_ne_zero.mpr hx).trans (Finset.single_le_sum (f := s)
      (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx))
  omega

theorem totalDegree_rot_le (haj : a ≠ j) (r : I → ℝ) (p : Poly I N) :
    (rot a j r p).totalDegree ≤ p.totalDegree := by
  classical
  rw [rot_eq haj]
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub _ _).trans (max_le (totalDegree_X_mul_pderiv_le _ _ _)
    (totalDegree_X_mul_pderiv_le _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
