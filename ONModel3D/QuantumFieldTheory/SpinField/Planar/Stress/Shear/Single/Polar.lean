module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

/-! Polarization at the first slot follows by passage to the limit
through the six-weight magnetic formula. At every other tensor slot
the ordered auxiliary kernel is identically zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

theorem symm_add (A D : Tensor) :
    symmetricPart (A+D) = symmetricPart A + symmetricPart D := by
  simp only [symmetricPart, transpose_add, smul_add]
  abel

theorem symm_smul (c : ℝ) (A : Tensor) : symmetricPart (c • A) = c • symmetricPart A := by
  rw [symmetricPart, symmetricPart, transpose_smul, ← smul_add, smul_comm]

theorem head_transpose (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Point 2) (y : Config 2 n) (A : Tensor) :
    head K Δ B l x y A.transpose = head K Δ B l x y A := by
  have he : symmetricPart A.transpose = symmetricPart A := by
    rw [symmetricPart, symmetricPart, transpose_transpose, add_comm]
  simp only [head, he]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem head_linear (B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) : IsLinearMap ℝ (head K Δ B l x y) := by
  have ht := head_limit hν hS h B l hx
  constructor
  · intro A D
    exact tendsto_nhds_unique (ht _) (((ht A).add (ht D)).congr fun t => by
      simp only [symm_add, splitStress_add])
  · intro c A
    rw [smul_eq_mul]
    exact tendsto_nhds_unique (ht _) (((ht A).const_mul c).congr fun t => by
      simp only [symm_smul, splitStress_smul])

theorem head_trace (B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) : head K Δ B l x y 1 = 0 := by
  have ht := head_limit hν hS h B l hx 1
  rw [symm_part (show (1 : Tensor).IsSymm by simp [IsSymm])] at ht
  simp only [splitStress_one] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem polarized (B : ℝ) : IsPolarized (ordered K Δ B) := by
  intro n l y hy i
  simp only [Function.update_eq_self]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      rw [← Fin.cons_self_tail l, ← Fin.cons_self_tail y]
      have hx : Function.Injective (Fin.cons (y 0) (Fin.tail y)) := by
        rwa [Fin.cons_self_tail]
      simp only [Fin.update_cons_zero, ordered_head]
      exact ⟨head_linear hν hS h B _ hx, head_transpose K Δ B _ _ _,
        head_trace hν hS h B _ hx⟩
    | succ j =>
      have hz (A : Tensor) : ordered K Δ B (n+1) (Function.update l j.succ (.inr A)) y = 0 :=
        ordered_tail K Δ B y (j := j) (D := A) (Function.update_self _ _ _)
      simp only [hz]
      exact ⟨⟨by simp, by simp⟩, by simp, by simp⟩

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
