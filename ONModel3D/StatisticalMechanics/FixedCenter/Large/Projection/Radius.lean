module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Visible

/-! The squared length of the projection to the hidden plane as a visible
polynomial, center-kernel/projection.md, lines 60–75. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial
open scoped BigOperators

variable {I : Type*} {N : ℕ+} {a b : Fin N}

/-- The squared radius of the hidden plane, written in visible coordinates. -/
def radius (a b : Fin N) (i : I) : Poly I N :=
  1 - ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), X (i, k) ^ 2

theorem ev_radius (hab : a ≠ b) (i : I) (σ : I → Spin N) :
    ev (radius a b i) σ = (σ i).val a ^ 2 + (σ i).val b ^ 2 := by
  classical
  have h : ∑ k, (σ i).val k ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere (σ i)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hs : ∑ k, (σ i).val k ^ 2 = (σ i).val a ^ 2 + (σ i).val b ^ 2 +
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), (σ i).val k ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => (σ i).val k ^ 2) hab,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k = a ∨ k = b)]
    congr 1
    · exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    · exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  simp only [radius, ev_sub, ev_one, ev_sum, ev_pow, ev_X]
  linarith only [h, hs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
