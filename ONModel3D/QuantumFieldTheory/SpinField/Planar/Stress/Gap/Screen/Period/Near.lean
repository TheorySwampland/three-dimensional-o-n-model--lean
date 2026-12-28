module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local

/-!
# Transverse smallness on the periodic grid
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem coarse (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ Coarse ν B := by
  obtain ⟨B,hB,hlocal⟩ := Local.bound hν ht
  refine ⟨B,hB,?_⟩
  intro R hR A hh L _ hL
  have hx := hlocal R hR A hh
    ((Grid.chart (L := L) (by omega)).mono (by omega : 12*R ≤ L-2))
  intro x hx' y hy'
  exact hx x hx' y hy' 0 0

theorem small (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hf : Flux) : Transverse ν := by
  obtain ⟨B,hB,hcoarse⟩ := coarse hν ht
  exact small_of_coarse ht hf hB hcoarse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near
end
