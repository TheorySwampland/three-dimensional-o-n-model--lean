module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Dirichlet

/-! Spectral step for a normalized cubic Hessian.
The inequality A ≤ A² forces every positive eigenvalue to be at
least one, where the weighted graph identity is an equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}

theorem form_basis (A : Matrix ι ι ℝ) (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (x : ι → ℝ) :
    form A x x = ∑ i, (x ⬝ᵥ (e i).ofLp) * (x ⬝ᵥ A *ᵥ (e i).ofLp) := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have he := congrArg (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) (e.sum_repr z)
  simp only [WithLp.ofLp_sum,WithLp.ofLp_smul,OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at he
  have hx : ∑ i, (x ⬝ᵥ (e i).ofLp) • (e i).ofLp = x := he
  exact calc
    form A x x = x ⬝ᵥ A *ᵥ (∑ i, (x ⬝ᵥ (e i).ofLp) • (e i).ofLp) := by rw [hx]; rfl
    _ = _ := by simp only [mulVec_sum,dotProduct_sum,mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem positive_eigenvector (hl : Linked A) (ha : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i, 0 < b i) (hu : ∀ i, (A *ᵥ b) i ≤ b i)
    (h2 : ∀ x, form A x x ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x))
    {r : ℝ} (hr : 0 < r) {x : ι → ℝ} (he : A *ᵥ x = r • x) :
    ∃ c : ℝ, A *ᵥ x = c • A *ᵥ b := by
  apply hl.mulVec_eq_smul ha hn hb hu
  have hx := h2 x
  unfold form at hx ⊢
  rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hx
  rw [he,dotProduct_smul,smul_eq_mul]
  exact le_of_mul_le_mul_left hx hr

theorem onePositive_normalized (hl : Linked A) (ha : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i, 0 < b i) (hu : ∀ i, (A *ᵥ b) i ≤ b i)
    (h2 : ∀ x, form A x x ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) : OnePositive A := by
  classical
  have hs := Matrix.isHermitian_iff_isSymm.mpr ha
  let e := hs.eigenvectorBasis
  apply onePositive_of_kernel ha (dotProductBilin ℝ ℝ (A *ᵥ b))
  intro x hx
  change (A *ᵥ b) ⬝ᵥ x = 0 at hx
  rw [dotProduct_comm] at hx
  rw [form_basis A e]
  apply Finset.sum_nonpos
  intro i _
  have he : A *ᵥ (e i).ofLp = hs.eigenvalues i • (e i).ofLp :=
    hs.mulVec_eigenvectorBasis i
  rcases le_or_gt (hs.eigenvalues i) 0 with hi | hi
  · rw [he,dotProduct_smul,smul_eq_mul,mul_left_comm,← sq]
    exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
  · obtain ⟨c,hc⟩ := positive_eigenvector hl ha hn hb hu h2 hi he
    rw [hc,dotProduct_smul,hx,smul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
