module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Transpose

/-! Identify each real coordinate row with its dual linear form. Directional matrix transposition then becomes ordinary composition on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι]

def form : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ℝ :=
  ∑ i : κ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).smulRight
    (ContinuousLinearMap.proj i)

theorem form_apply (x y : κ → ℝ) : form x y = ∑ i, x i * y i := by
  rw [form,_root_.sum_apply,_root_.sum_apply]
  rfl

theorem form_single (x : κ → ℝ) (i : κ) : form x (Pi.single i 1) = x i := by
  rw [form_apply]
  simp [Pi.single_apply]

theorem form_injective : Function.Injective (form (κ := κ)) := by
  intro x y h
  funext i
  rw [← form_single x i,← form_single y i,h]

theorem form_transpose (A : (ι → ℝ) →L[ℝ] κ → ℝ) (x : κ → ℝ) :
    form (transpose A x) = (form x).comp A := by
  ext1 y
  rw [ContinuousLinearMap.comp_apply,form_apply,form_apply]
  simp only [Flow.apply_eq_sum (transpose A),Flow.apply_eq_sum A,transpose_entry,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (Flow.entry _ _ _),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
