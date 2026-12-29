module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Definition
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Matrix

/-! # Gram representation of finite angular bonds -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

variable {σ : Type*}

private theorem entrywise_pow_posSemidef {A : Matrix σ σ ℝ} (hA : A.PosSemidef) (n : ℕ) :
    (of fun i j => A i j ^ n).PosSemidef := by
  induction n with
  | zero =>
    simpa only [gram, Real.inner_apply, mul_one, pow_zero] using
      (posSemidef_gram ℝ (fun _ : σ => (1 : ℝ)))
  | succ n ih =>
    simpa only [pow_succ, hadamard, of_apply] using ih.hadamard hA

private theorem entrywise_exp_posSemidef {A : Matrix σ σ ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  let F (k : ℕ) : Matrix σ σ ℝ := ((k.factorial : ℝ)⁻¹) • of (fun i j => A i j ^ k)
  have hF : HasSum F (A.map Real.exp) := by
    change HasSum (fun k i j => (k.factorial : ℝ)⁻¹ * A i j ^ k)
      (fun i j => Real.exp (A i j))
    simp only [Pi.hasSum, Real.exp_eq_exp_ℝ]
    intro i j
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A i j)
  exact PosSemidef.of_hasSum hF fun k =>
    (entrywise_pow_posSemidef hA k).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The bond kernel on any spin table is positive semidefinite. -/
theorem bond_posSemidef {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) :
    (of fun i j => bond β (S i) (S j)).PosSemidef := by
  exact entrywise_exp_posSemidef ((posSemidef_gram ℝ (fun i => (S i).val)).smul hβ)

/-- A finite real positive semidefinite matrix factors as a real Gram matrix. -/
theorem real_gram_factor [Fintype σ] [DecidableEq σ] {A : Matrix σ σ ℝ} (hA : A.PosSemidef) :
    ∃ Q : Matrix σ σ ℝ, A = Qᴴ * Q := by
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨Q, hQ⟩

/-- The bonds of a finite spin table are real inner products of a family of vectors. -/
theorem bond_gram [Fintype σ] {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) :
    ∃ v : σ → EuclideanSpace ℝ σ, ∀ i j, bond β (S i) (S j) = ⟪v i, v j⟫_ℝ := by
  classical
  obtain ⟨Q, hQ⟩ := real_gram_factor (bond_posSemidef hβ S)
  let v (i : σ) : EuclideanSpace ℝ σ := WithLp.toLp 2 (fun k => Q k i)
  have hv : gram ℝ v = Qᴴ * Q :=
    gram_eq_conjTranspose_mul (EuclideanSpace.basisFun σ ℝ) v
  exact ⟨v, fun i j => congrArg (fun A : Matrix σ σ ℝ => A i j) (hQ.trans hv.symm)⟩

variable {B : Type*} [Fintype B]

/-- The interlayer kernel is positive semidefinite. -/
theorem vertical_posSemidef {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) :
    (vertical (B := B) β S).PosSemidef := by
  let A (i : B) : Matrix (B → σ) (B → σ) ℝ :=
    β • gram ℝ (fun x : B → σ => (S (x i)).val)
  have hA : (∑ i, A i).PosSemidef :=
    posSemidef_sum Finset.univ fun i _ => (posSemidef_gram ℝ _).smul hβ
  convert entrywise_exp_posSemidef hA using 1
  ext x y
  change (∏ i, Real.exp (β * ⟪(S (x i)).val, (S (y i)).val⟫_ℝ)) =
    Real.exp ((∑ i, A i) x y)
  rw [Matrix.sum_apply, Real.exp_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel
end
