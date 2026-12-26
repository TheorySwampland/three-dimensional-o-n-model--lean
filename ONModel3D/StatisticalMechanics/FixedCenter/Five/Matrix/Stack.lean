module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Shift
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! Stacking independent replicas of a velocity field and its Jacobian.
The first coordinate is the replica, the second the site. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix
open scoped NNReal Kronecker

variable {κ ι : Type*}

/-- The table in replica `b`. -/
def replica (x : κ × ι → ℝ) (b : κ) : ι → ℝ := fun i => x (b, i)

/-- The velocity of all the replicas. -/
def stack (κ : Type*) (u : (ι → ℝ) → ι → ℝ) (x : κ × ι → ℝ) (p : κ × ι) : ℝ :=
  u (replica x p.1) p.2

theorem replica_stack (u : (ι → ℝ) → ι → ℝ) (x : κ × ι → ℝ) (b : κ) :
    replica (stack κ u x) b = u (replica x b) := rfl

variable [Fintype κ] [Fintype ι]

theorem dot_replica (x y : κ × ι → ℝ) :
    x ⬝ᵥ y = ∑ b, (replica x b) ⬝ᵥ (replica y b) := Fintype.sum_prod_type _

theorem UpperField.stack {u : (ι → ℝ) → ι → ℝ} {C : ℝ} (h : UpperField u C) :
    UpperField (stack κ u) C := by
  intro x y
  rw [dot_replica, dot_replica, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h (replica x b) (replica y b)

theorem lipschitzWith_stack {u : (ι → ℝ) → ι → ℝ} {K : ℝ≥0} (h : LipschitzWith K u) :
    LipschitzWith K (stack κ u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨b, i⟩
  have hd : dist (replica x b) (replica y b) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y (b, j)
  exact (dist_le_pi_dist (u (replica x b)) (u (replica y b)) i).trans
    ((h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))

variable [DecidableEq κ]

/-- Block diagonal matrix in replica-first order. -/
def block (J : κ → Matrix ι ι ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  (Matrix.blockDiagonal J).submatrix Prod.swap Prod.swap

omit [Fintype κ] [Fintype ι] in
theorem block_apply (J : κ → Matrix ι ι ℝ) (b c : κ) (i j : ι) :
    block J (b, i) (c, j) = if b = c then J b i j else 0 := rfl

theorem block_mulVec (J : κ → Matrix ι ι ℝ) (x : κ × ι → ℝ) (b : κ) (i : ι) :
    (block J *ᵥ x) (b, i) = (J b *ᵥ replica x b) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block_apply, replica,
    ite_mul, Finset.sum_ite_irrel]

theorem hsSq_block (J : κ → Matrix ι ι ℝ) : hsSq (block J) = ∑ b, hsSq (J b) := by
  simp [hsSq, Fintype.sum_prod_type, block_apply, ite_pow, Finset.sum_ite_irrel]

variable [DecidableEq ι] {u : (ι → ℝ) → ι → ℝ} {x : κ × ι → ℝ}

theorem hasFDerivAt_stack {J : κ → Matrix ι ι ℝ}
    (hd : ∀ b, HasFDerivAt u (lin (J b)) (replica x b)) :
    HasFDerivAt (stack κ u) (lin (block J)) x := by
  rw [hasFDerivAt_pi']
  rintro ⟨b, i⟩
  let p : (κ × ι → ℝ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (b, j))
  have h := (hasFDerivAt_pi'.mp (hd b) i).comp x p.hasFDerivAt
  apply h.congr_fderiv
  exact ContinuousLinearMap.ext fun v => (block_mulVec J v b i).symm

theorem jacobian_stack (hd : ∀ b, DifferentiableAt ℝ u (replica x b)) :
    jacobian (stack κ u) x = block (fun b => jacobian u (replica x b)) := by
  rw [jacobian, (hasFDerivAt_stack fun b => hasFDerivAt_jacobian (hd b)).fderiv]
  exact LinearMap.toMatrix'_toLin' _

theorem hsSq_jacobian_stack (hd : ∀ b, DifferentiableAt ℝ u (replica x b)) :
    hsSq (jacobian (stack κ u) x) = ∑ b, hsSq (jacobian u (replica x b)) := by
  rw [jacobian_stack hd, hsSq_block]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
