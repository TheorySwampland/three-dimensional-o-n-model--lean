module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Visible

/-! Averaging a polynomial over the angles of the hidden plane,
center-kernel/projection.md, lines 60–75 and 160–175. Against visible
tests every polynomial can be replaced by a visible one of no larger
degree. The angle moments follow from one integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang
open scoped BigOperators

variable {I : Type*} [Fintype I] {N : ℕ+} {a b : Fin N}

theorem integral_mul_rot [DecidableEq I] (hab : a ≠ b) (i : I) {A : Poly I N}
    (hA : rot a b (Pi.single i 1) A = 0) (p : Poly I N) :
    ∫ σ, ev (A * rot a b (Pi.single i 1) p) σ ∂prior I N = 0 := by
  have h := integral_rot hab (Pi.single i 1) (A * p)
  rwa [Derivation.leibniz, hA, smul_zero, add_zero, smul_eq_mul] at h

/-- The squared radius of the hidden plane, written in visible coordinates. -/
def radius (a b : Fin N) (i : I) : Poly I N :=
  1 - ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), X (i, k) ^ 2

omit [Fintype I] in
theorem ev_radius (hab : a ≠ b) (i : I) (σ : I → Spin N) :
    ev (radius a b i) σ = (σ i).val a ^ 2 + (σ i).val b ^ 2 := by
  classical
  have h : ∑ k, (σ i).val k ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere (σ i)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hs : ∑ k, (σ i).val k ^ 2 = (σ i).val a ^ 2 + (σ i).val b ^ 2 +
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), (σ i).val k ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => (σ i).val k ^ 2) hab, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => k = a ∨ k = b)]
    congr 1
    · exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    · exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  simp only [radius, ev_sub, ev_one, ev_sum, ev_pow, ev_X]
  linarith only [h, hs]

theorem angle_moment [DecidableEq I] (hab : a ≠ b) (i : I) {A : Poly I N}
    (hA : rot a b (Pi.single i 1) A = 0) (k l : ℕ) :
    ((k : ℝ) + 1) * ∫ σ, ev (A * (X (i, a) ^ k * X (i, b) ^ (l + 2))) σ ∂prior I N =
      ((l : ℝ) + 1) * ∫ σ, ev (A * (X (i, a) ^ (k + 2) * X (i, b) ^ l)) σ ∂prior I N := by
  have h := integral_mul_rot hab i hA (X (i, a) ^ (k + 1) * X (i, b) ^ (l + 1))
  have he : rot a b (Pi.single i 1) (X (i, a) ^ (k + 1) * X (i, b) ^ (l + 1) : Poly I N) =
      ((l : ℝ) + 1) • (X (i, a) ^ (k + 2) * X (i, b) ^ l) +
        (-((k : ℝ) + 1)) • (X (i, a) ^ k * X (i, b) ^ (l + 2)) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, rot_X_target, rot_X_source hab,
      Pi.single_eq_same, map_one, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
      MvPolynomial.smul_eq_C_mul, map_add, map_neg, map_natCast, map_one, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [he, mul_add, integral_ev_add, mul_smul_comm, mul_smul_comm, integral_ev_smul,
    integral_ev_smul] at h
  linarith only [h]

theorem angle_first [DecidableEq I] (hab : a ≠ b) (i : I) {A : Poly I N}
    (hA : rot a b (Pi.single i 1) A = 0) :
    ∫ σ, ev (A * X (i, a)) σ ∂prior I N = 0 := by
  have h := integral_mul_rot hab i hA (X (i, b))
  rwa [rot_X_target, Pi.single_eq_same, map_one, one_mul] at h

theorem angle_odd [DecidableEq I] (hab : a ≠ b) (i : I) {A : Poly I N}
    (hA : rot a b (Pi.single i 1) A = 0) (k : ℕ) :
    ∫ σ, ev (A * (X (i, a) ^ k * X (i, b))) σ ∂prior I N = 0 := by
  have h := integral_mul_rot hab i hA (X (i, a) ^ (k + 1))
  have he : rot a b (Pi.single i 1) (X (i, a) ^ (k + 1) : Poly I N) =
      (-((k : ℝ) + 1)) • (X (i, a) ^ k * X (i, b)) := by
    simp only [Derivation.leibniz_pow, rot_X_source hab, Pi.single_eq_same, map_one, one_mul,
      smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, MvPolynomial.smul_eq_C_mul, map_add, map_neg,
      map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, mul_smul_comm, integral_ev_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (by positivity))

/-- The two reductions of a pair of hidden exponents. -/
theorem angle_step [DecidableEq I] (hab : a ≠ b) (i : I) {A : Poly I N}
    (hA : rot a b (Pi.single i 1) A = 0) (k l : ℕ) :
    (∫ σ, ev (A * (X (i, a) ^ k * X (i, b) ^ (l + 2))) σ ∂prior I N =
      ((l : ℝ) + 1) / (k + l + 2) *
        ∫ σ, ev (A * (radius a b i * (X (i, a) ^ k * X (i, b) ^ l))) σ ∂prior I N) ∧
    (∫ σ, ev (A * (X (i, a) ^ (k + 2) * X (i, b) ^ l)) σ ∂prior I N =
      ((k : ℝ) + 1) / (k + l + 2) *
        ∫ σ, ev (A * (radius a b i * (X (i, a) ^ k * X (i, b) ^ l))) σ ∂prior I N) := by
  have h := angle_moment hab i hA k l
  have hs : ∫ σ, ev (A * (radius a b i * (X (i, a) ^ k * X (i, b) ^ l))) σ ∂prior I N =
      ∫ σ, ev (A * (X (i, a) ^ (k + 2) * X (i, b) ^ l)) σ ∂prior I N +
        ∫ σ, ev (A * (X (i, a) ^ k * X (i, b) ^ (l + 2))) σ ∂prior I N := by
    rw [← integral_ev_add]
    refine integral_congr_ev fun σ => ?_
    simp only [ev_mul, ev_add, ev_radius hab, ev_pow, ev_X]
    ring
  have hp : (0 : ℝ) < k + l + 2 := by positivity
  rw [hs]
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
    linarith only [h]
  · rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
    linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
