module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Law

/-! Each linear projection of a finite record uses one test with the same region of support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Critical QFTInfra.Foundation

variable {k : ℕ} {O : Set (Point 2)} {f : Fin k → SpinTest 2}

def observe (f : Fin k → SpinTest 2) (ω : Field 2) : Fin k → ℝ := fun i => ω (f i)

theorem scale_test (f : Fin k → SpinTest 2) (u : Fin k → ℝ) (ω : Field 2) :
    Bridge.form u (observe f ω) = ω (∑ i, u i • f i) := by
  simp only [Bridge.form,observe,map_sum,map_smul,smul_eq_mul]

theorem inside_sum (hf : ∀ i, Recovery.Block.Inside O (f i)) (u : Fin k → ℝ) :
    Recovery.Block.Inside O (∑ i, u i • f i) :=
  Transformation.Vector.sum_supported (fun i => (hf i).1) (fun i => (hf i).2) u Finset.univ

theorem continuous_observe (f : Fin k → SpinTest 2) : Continuous (observe f) :=
  continuous_pi fun i => continuous_eval_const (f i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
