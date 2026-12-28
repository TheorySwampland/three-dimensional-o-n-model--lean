module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Compactness

/-! # Pinning observations as scalar tempered fields -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ} {C : ℝ}

theorem measurable_reading (hb : Laplace.Bounds ν.toMeasure (H ν s) (Hπ ν s) C)
    (q : ℕ) (f : RealTest) : Measurable (reading ν s q f) :=
  (hb.bounded_read _ _).meas

theorem measurable_eval (f : RealTest) :
    Measurable (fun ω : SpinField.Field 1 => ω (componentTest 0 f)) :=
  (continuous_eval_const (componentTest 0 f)).measurable

def evaluate (x : Point 2) : SpinField.Field 1 :=
  (EuclideanSpace.proj (0 : Fin (1 : ℕ+))).comp (OrderedPhase.evaluate 1 x)

def grid (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (σ : SpinConfiguration 2) :
    SpinField.Field 1 :=
  ∑ x ∈ box (q ^ 2), ((q : ℝ) ^ (-(5 / 2 : ℝ)) * (H ν s x σ - 1)) • evaluate (point q x)

theorem grid_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (σ : SpinConfiguration 2)
    (f : SpinTest 1) :
    grid ν s q σ f = reading ν s q (projectTest 0 f) σ := by
  rw [grid, sum_apply, reading, Laplace.read]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (q : ℝ) ^ (-(5 / 2 : ℝ)) * (H ν s i σ - 1) * f (point q i) 0 = _
  rw [weight, projectTest_apply]
  ring

theorem grid_component (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ)
    (σ : SpinConfiguration 2) (f : RealTest) :
    grid ν s q σ (componentTest 0 f) = reading ν s q f σ := by
  rw [grid_apply, project_component, ite_eq_left rfl]

theorem measurable_grid (hb : Laplace.Bounds ν.toMeasure (H ν s) (Hπ ν s) C) (q : ℕ) :
    Measurable (grid ν s q) := by
  let G (u : Site → ℝ) : SpinField.Field 1 :=
    ∑ x ∈ box (q ^ 2), ((q : ℝ) ^ (-(5 / 2 : ℝ)) * (u x - 1)) • evaluate (point q x)
  have hG : Continuous G := continuous_finsetSum _ fun x _ =>
    (continuous_const.mul ((continuous_apply x).sub continuous_const)).smul continuous_const
  exact hG.measurable.comp (Measurable.of_eval hb.measurable)

def law (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) : FieldLaw 1 :=
  ν.map (grid ν s q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
