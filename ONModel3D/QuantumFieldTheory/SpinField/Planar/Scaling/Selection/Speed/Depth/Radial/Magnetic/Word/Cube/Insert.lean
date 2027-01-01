module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Factor

/-! A positive observable inside its own cube pays its free
expectation against any nonnegative exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

def avg (s : ℕ) (Z : Observable) := ∫ σ, Z σ ∂(freeCube s).toMeasure

def Local (s : ℕ) (Z : Observable) :=
  Continuous Z ∧ DependsOn Z (box s : Set Site) ∧ ∀ σ, 0 ≤ Z σ

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) :=
  ∀ r : ℕ, 1 ≤ r → ∀ (z : Site) (Z T : Observable),
    Local r Z → Far r z T → (∀ σ, 0 ≤ T σ) →
    (∫ σ, Z (StatisticalMechanics.shift z σ) * T σ ∂ν.toMeasure) ≤
      C * avg r Z * ∫ σ, factor ν (localCut r z) σ * T σ ∂ν.toMeasure

theorem insert (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), Estimate ν C := by
  obtain ⟨C,hC,h⟩ := centered hν ht
  refine ⟨C,hC,?_⟩
  intro r hr z Z T hZ hT hp
  have he := h r hr _ _ hZ.1 hZ.2.1 hZ.2.2 hT.center (fun _ => hp _)
  have hi := integral_translate_mul (X := Z) (H := T) hν z
    (.of_continuous hZ.1) (.of_continuous hT.1)
  have hj := integral_translate_mul (X := factor ν (cuts r)) (H := T) hν z
    (.of_continuous (continuous_factor _ _)) (.of_continuous hT.1)
  simp only [factor_translate hν] at hj
  erw [← hj] at he
  exact hi.trans_le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
