module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border

/-! Transpose the finite exterior system in its given coordinate basis. Inverse and transpose commute on the open set of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Network.Flow (entry cell matrix_ext apply_eq_sum)
open scoped Classical _root_.Ring

variable {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Fintype ρ]

def transpose : ((ι → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ι → ℝ :=
  ∑ p : ι × κ, (entry p.2 p.1).smulRight (Flow.cell p.1 p.2)

theorem transpose_entry (A : (ι → ℝ) →L[ℝ] κ → ℝ) (i : ι) (j : κ) :
    entry i j (transpose A) = entry j i A := by
  rw [transpose,_root_.sum_apply,map_sum]
  refine (Finset.sum_eq_single (i,j) (fun q _ hq => ?_) fun h =>
    (h (Finset.mem_univ _)).elim).trans ?_
  · rw [ContinuousLinearMap.smulRight_apply,map_smul,Flow.entry_cell,ite_eq_right,smul_zero]
    rintro ⟨rfl,rfl⟩
    exact hq rfl
  rw [ContinuousLinearMap.smulRight_apply,map_smul,Flow.entry_cell,
    ite_eq_left ⟨rfl,rfl⟩,smul_eq_mul,mul_one]

theorem entries (A : (ι → ℝ) →L[ℝ] κ → ℝ) (B : (ρ → ℝ) →L[ℝ] ι → ℝ)
    (i : κ) (j : ρ) : entry i j (A.comp B) = ∑ k, entry i k A * entry k j B :=
  apply_eq_sum A (B (Pi.single j 1)) i

theorem transpose_comp (A : (ι → ℝ) →L[ℝ] κ → ℝ) (B : (ρ → ℝ) →L[ℝ] ι → ℝ) :
    transpose (A.comp B) = (transpose B).comp (transpose A) := by
  refine matrix_ext fun i j => ?_
  rw [transpose_entry,entries,entries]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_entry,transpose_entry,mul_comm]

theorem transpose_one : transpose (1 : (κ → ℝ) →L[ℝ] κ → ℝ) = 1 := by
  refine matrix_ext fun i j => ?_
  rw [transpose_entry]
  change (Pi.single i (1:ℝ) : κ → ℝ) j = (Pi.single j (1:ℝ) : κ → ℝ) i
  simp [Pi.single_apply,eq_comm]

theorem transpose_mul (A B : (κ → ℝ) →L[ℝ] κ → ℝ) :
    transpose (A*B) = transpose B * transpose A :=
  transpose_comp A B

theorem transpose_unit {A : (κ → ℝ) →L[ℝ] κ → ℝ} (h : IsUnit A) :
    IsUnit (transpose A) := by
  refine ⟨⟨transpose A,transpose A⁻¹ʳ,?_,?_⟩,rfl⟩
  · rw [← transpose_mul,_root_.Ring.inverse_mul_cancel _ h,transpose_one]
  rw [← transpose_mul,_root_.Ring.mul_inverse_cancel _ h,transpose_one]

theorem transpose_inverse {A : (κ → ℝ) →L[ℝ] κ → ℝ} (h : IsUnit A) :
    (transpose A)⁻¹ʳ = transpose A⁻¹ʳ := by
  have hu : transpose A * transpose A⁻¹ʳ = 1 := by
    rw [← transpose_mul,_root_.Ring.inverse_mul_cancel _ h,transpose_one]
  calc
    _ = (transpose A)⁻¹ʳ * (transpose A * transpose A⁻¹ʳ) := by rw [hu,mul_one]
    _ = _ := by rw [← mul_assoc,_root_.Ring.inverse_mul_cancel _ (transpose_unit h),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
