module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family

/-! All tensor components can use a common finite index set.
Symmetric pairs are assigned the very same table, so symmetry
persists at every fixed width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space)
open Stress.Visible.Spin (Family)

variable {K : Kernel 2} {μ : FieldLaw 2} {Δ p : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Table

variable {ι : Type} [DecidableEq ι] {N : ι → ℕ}

def select (A : ∀ k, Table (Fin (N k))) (i : ι) : Table (Σ k, Fin (N k)) :=
  ⟨fun k => (A k.1).term k.2, fun k => if k.1 = i then (A k.1).coeff k.2 else 0⟩

variable [Fintype ι] {G : ScalarStressKernel 2 (Fin 2)}

theorem vector_select (A : ∀ k, Table (Fin (N k))) (i : ι) :
    vector G Δ (select A i) = vector G Δ (A i) := by
  rw [vector, Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [select, ite_true, vector]
  · intro j _ hj
    simp only [select, ite_eq_right hj, zero_smul, Finset.sum_const_zero]

theorem represents_select {A : ∀ k, Table (Fin (N k))} {V : ι → Space G Δ}
    (h : ∀ i, (A i).Represents G Δ p (V i)) (i : ι) :
    (select A i).Represents G Δ p (V i) := by
  refine ⟨fun k => (h k.1).valid k.2, (h i).mode, ?_⟩
  rw [vector_select]
  exact (h i).band

end Table

theorem symmetric_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (p : ℝ) (V : Family (Space (magneticExtension K) Δ))
    (hs : ∀ i j, V i j = V j i) (hv : ∀ i j, Mode (magneticExtension K) Δ 3 (V i j)) :
    ∃ (ι : Type) (_ : Fintype ι) (A : Family (Table ι)), (∀ i j, A i j = A j i) ∧
      ∀ i j, (A i j).Represents (magneticExtension K) Δ p (V i j) := by
  have he (k : Fin 3 × Fin 3) := exists_table hν hS h ht p (hv k.1 k.2)
  choose N U hu using he
  refine ⟨Σ k, Fin (N k), inferInstance,
    fun i j => Table.select U (min i j, max i j), ?_, ?_⟩
  · intro i j
    simp only [min_comm i j, max_comm i j]
  · intro i j
    have hm := Table.represents_select (V := fun k : Fin 3 × Fin 3 => V k.1 k.2)
      hu (min i j, max i j)
    have hv' : V (min i j) (max i j) = V i j := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
      · rw [min_eq_right hji, max_eq_left hji, hs]
    exact hv' ▸ hm

theorem stressEntry_eq_tensor (K : Kernel 2) (Δ B : ℝ) :
    stressEntry K Δ B = WardFlux.Single.tensor K Δ B := rfl

theorem stress_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (p B : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (A : Family (Table ι)), (∀ i j, A i j = A j i) ∧
      ∀ i j, (A i j).Represents (magneticExtension K) Δ p (stressEntry K Δ B i j) :=
  symmetric_table hν hS h ht p (stressEntry K Δ B) (stressEntry_symmetric K Δ B)
    (stressEntry_mode hν hS h B)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
