module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Realization
import Mathlib.Tactic.Linarith

/-! Choose a common finite family for both directions of prediction.
Its normalized scalar readings agree exactly with the magnetic
cylinders along each row of the realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {η c C : ℝ}

theorem forecast (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    {A B : ℕ → Finset Site} (hw : Panel.Measured (fun i => XY.freeState (b i)) a A B)
    {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∃ X : Fin N → Cell annulus, ∀ᶠ i : ℕ in atTop,
      let W := fun j σ => (X j).row.apply (Real.sqrt 2 • ((z i).val • S (a i) σ))
      Panel.Predicts (XY.freeState (b i)) W (A i) (B i) d ∧
      Panel.Predicts (XY.freeState (b i)) W (B i) (A i) d := by
  have hD : {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} ⊆ annulus := by
    rintro x ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  have ho : IsOpen annulus :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨N,Y,hy⟩ := hw.finite hd hD hS (Smooth.realization hS h hg hη hc hC ho)
  choose X hx using fun j => (Y j).encode
  refine ⟨N,X,?_⟩
  filter_upwards [hy] with i hi
  simpa only [hx] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
