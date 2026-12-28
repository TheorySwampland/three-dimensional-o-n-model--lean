module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-! An ordered auxiliary kernel records the magnetic words and the
leading split tensor only. All terms with any further tensor vanish.
This is used solely for single-slot identities. In particular the
auxiliary kernel has no permutation or positivity requirement. -/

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

def head (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Point 2) (y : Config 2 n) (A : Tensor) : ℝ :=
  limUnder (𝓝[>] 0) fun t =>
    splitStress (magneticExtension K) Δ B t (symmetricPart A) x l y

def ordered (K : Kernel 2) (Δ B : ℝ) : ScalarStressKernel 2 (Fin 2)
  | 0, l, y => magneticExtension K 0 l y
  | m+1, l, y => match l 0 with
    | .inl _ => magneticExtension K (m+1) l y
    | .inr A => head K Δ B (Fin.tail l) (y 0) (Fin.tail y) A

theorem ordered_spin (K : Kernel 2) (Δ B : ℝ) (n : ℕ) (l : Fin n → Fin 2) :
    ordered K Δ B n (.inl ∘ l) = K n l := by
  cases n <;> exact magneticExtension_spin K _ l

theorem ordered_head (K : Kernel 2) (Δ B : ℝ) (A : Tensor)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Point 2) (y : Config 2 n) :
    ordered K Δ B (n+1) (Fin.cons (.inr A) l) (Fin.cons x y) = head K Δ B l x y A := by
  simp only [ordered, Fin.cons_zero, Fin.tail_cons]

theorem ordered_pair (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    Inversion.pair (ordered K Δ B) Δ l y = Inversion.pair (magneticExtension K) Δ l y := rfl

theorem symm_part {A : Tensor} (hA : A.IsSymm) : symmetricPart A = A := by
  rw [symmetricPart, hA.eq, ← two_smul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]

theorem head_eq_single (K : Kernel 2) (Δ B : ℝ) (A : Tensor)
    (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n) :
    head K Δ B (.inl ∘ l) x y A = single K Δ B (symmetricPart A) l (x,y) := rfl

theorem split_zero (K : Kernel 2) (Δ B t : ℝ) (A : Tensor)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Point 2) (y : Config 2 n)
    {j : Fin n} {D : Tensor} (hj : l j = .inr D) :
    splitStress (magneticExtension K) Δ B t A x l y = 0 := by
  have hz (i : Fin 2) :
      magneticExtension K (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) l)) = 0 :=
    magneticExtension_tensor K (i := j.succ.succ) (A := D) (by simp [hj])
  simp [splitStress, hz]

theorem head_zero (K : Kernel 2) (Δ B : ℝ) (A : Tensor)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Point 2) (y : Config 2 n)
    {j : Fin n} {D : Tensor} (hj : l j = .inr D) : head K Δ B l x y A = 0 := by
  unfold head
  simp only [split_zero K Δ B _ _ _ _ _ hj]
  exact tendsto_const_nhds.limUnder_eq

theorem ordered_tail (K : Kernel 2) (Δ B : ℝ) {l : Fin (n+1) → Fin 2 ⊕ Tensor}
    (y : Config 2 (n+1)) {j : Fin n} {D : Tensor} (hj : l j.succ = .inr D) :
    ordered K Δ B (n+1) l y = 0 := by
  rw [ordered]
  cases h : l 0 with
  | inl i => exact congrFun (magneticExtension_tensor K hj) y
  | inr A => exact head_zero K Δ B A _ _ _ (j := j) (D := D) hj

theorem cases_label (l : Fin n → Fin 2 ⊕ Tensor) :
    (∃ v : Fin n → Fin 2, l = .inl ∘ v) ∨ ∃ j D, l j = .inr D := by
  by_cases h : ∃ j D, l j = .inr D
  · exact .inr h
  left
  refine ⟨Sum.elim id (fun _ => 0) ∘ l, ?_⟩
  funext i
  simp only [Function.comp_apply]
  cases hi : l i with
  | inl j => rfl
  | inr A => exact (h ⟨i,A,hi⟩).elim

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem head_limit (B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) (A : Tensor) :
    Tendsto (fun t => splitStress (magneticExtension K) Δ B t (symmetricPart A) x l y)
      (𝓝[>] 0) (𝓝 (head K Δ B l x y A)) := by
  rcases cases_label l with ⟨v,rfl⟩ | ⟨i,D,hi⟩
  · exact single_of_scaling hν hS h _ B v (p := (x,y)) hx
  · simp only [split_zero K Δ B _ _ _ _ _ hi, head_zero K Δ B A _ _ _ hi]
    exact tendsto_const_nhds

theorem splitting (B : ℝ) : HasPointSplitting (ordered K Δ B) Δ B := by
  intro n l y x hx A hA
  rw [ordered_head]
  have ht := head_limit hν hS h B l hx A
  rw [symm_part hA] at ht
  exact ht

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
