module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Projection

/-! Summing the exterior tests against the long-period list
commutes with the right hand change of coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic

open scoped Matrix

variable {κ τ ι σ K J : Type} [Fintype τ] [Fintype ι]
    [Fintype σ] [Fintype κ] [Fintype K] [CommRing J] [Algebra ℝ J]

omit [Fintype κ] in
theorem combine (B : κ → K → ℝ) (x : K → ι → J) (y : K → σ → J)
    (W : Matrix ι ι J) (E : Matrix σ ι J)
    (h : ∀ k v, y k ⬝ᵥ (E *ᵥ v) = x k ⬝ᵥ (W *ᵥ v)) :
    (Matrix.of fun i j => ∑ k, B i k • x k j) * W =
      (Matrix.of fun i => ∑ k, algebraMap ℝ J (B i k) • y k) * E := by
  classical
  ext i j
  have he (k : K) : ∑ a, x k a * W a j = ∑ a, y k a * E a j := by
    have ht := h k (Pi.single j 1)
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at ht
    exact ht.symm
  simp only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,mul_assoc]
  simp only [Algebra.smul_def,mul_assoc]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,he]

theorem project (Q : Matrix ι τ J) (P : Matrix τ κ J)
    (B : κ → K → ℝ) (x : K → ι → J) (y : K → σ → J)
    (W : Matrix ι ι J) (E : Matrix σ ι J)
    (h : ∀ k v, y k ⬝ᵥ (E *ᵥ v) = x k ⬝ᵥ (W *ᵥ v)) :
    Q * (P * (Matrix.of fun i j => ∑ k, B i k • x k j)) * W =
      Q * (P * ((Matrix.of fun i => ∑ k, algebraMap ℝ J (B i k) • y k) * E)) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,combine B x y W E h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic
