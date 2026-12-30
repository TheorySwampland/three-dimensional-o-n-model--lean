module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Matrix

/-! For fixed finite sizes it suffices to estimate scalar entries of matrices, rows and columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology Classical

variable {I κ ι : Type*} [Fintype κ] [Fintype ι] {r : ℝ} {l : Filter I}

theorem matrix_expansion (L : (ι → ℝ) →L[ℝ] κ → ℝ) :
    (∑ q : κ × ι, entry q.1 q.2 L • cell q.1 q.2) = L := by
  apply matrix_ext
  intro i j
  rw [map_sum]
  refine (Finset.sum_eq_single (i,j) (fun q _ hq => ?_) fun h =>
    (h (Finset.mem_univ _)).elim).trans ?_
  · rw [map_smul,entry_cell,ite_eq_right,smul_zero]
    rintro ⟨rfl,rfl⟩
    exact hq rfl
  rw [map_smul,entry_cell,ite_eq_left ⟨rfl,rfl⟩,smul_eq_mul,mul_one]

theorem Varies.matrix {f : I → ℕ → (ι → ℝ) →L[ℝ] κ → ℝ} {g : ℕ → (ι → ℝ) →L[ℝ] κ → ℝ}
    (h : ∀ a b, Varies l r (fun i n => entry a b (f i n)) (fun n => entry a b (g n))) :
    Varies l r f g := by
  have ht := Varies.sum (fun q : κ × ι => (h q.1 q.2).scale (cell q.1 q.2)) Finset.univ
  simpa only [matrix_expansion] using ht

theorem tendsto_matrix {f : I → (ι → ℝ) →L[ℝ] κ → ℝ} {g : (ι → ℝ) →L[ℝ] κ → ℝ}
    (h : ∀ a b, Tendsto (fun i => entry a b (f i)) l (𝓝 (entry a b g))) :
    Tendsto f l (𝓝 g) := by
  have ht := tendsto_finsetSum Finset.univ fun q (_ : q ∈ (Finset.univ : Finset (κ × ι))) =>
    (h q.1 q.2).smul_const (cell q.1 q.2)
  simpa only [matrix_expansion] using ht

theorem vector_expansion (x : ι → ℝ) : (∑ j, x j • (Pi.single j (1:ℝ) : ι → ℝ)) = x := by
  funext i
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

theorem Decay.column {f : ℕ → ι → ℝ} (h : ∀ i, Decay r fun n => f n i) :
    Decay r f := by
  have ht := Decay.sum (fun i => (h i).scale (Pi.single i (1:ℝ) : ι → ℝ)) Finset.univ
  simpa only [vector_expansion] using ht

theorem row_expansion (L : (ι → ℝ) →L[ℝ] ℝ) :
    (∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) = L := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.sum_apply]
  conv_rhs => rw [← vector_expansion x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact mul_comm _ _

theorem Decay.row {f : ℕ → (ι → ℝ) →L[ℝ] ℝ}
    (h : ∀ i, Decay r fun n => f n (Pi.single i 1)) : Decay r f := by
  have ht := Decay.sum (fun i => (h i).scale
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) Finset.univ
  simpa only [row_expansion] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
