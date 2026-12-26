module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Join.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Sign
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign
import MaximalCorrelation.Covariance

/-! The signed quadratic test passes to a sample on its witnessing
tail. This gives Cauchy–Schwarz for two independent opposite windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter StatisticalMechanics.PhaseDiagram.Decay
open NonGaussian.Harmonic.Magnetic (mesh)
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {f g u v : RealTest}

theorem Snapshot.defect_self_nonneg (h : Snapshot ν S z μ U) (hf : HasCompactSupport ⇑f)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f f u v := by
  refine ge_of_tendsto' (tendsto_defect h.limit f f u v) fun j => ?_
  rw [law_defect ν h.raw z (mesh j) hf hu.1 hv.1]
  exact mul_nonneg zero_le_two
    (Graph.State.deficit_nonneg (NonGaussian.Threshold.state_of_free h.free) (by decide) _
      (Split.weight_nonneg z (mesh j) hu) (Split.weight_nonneg z (mesh j) hv))

theorem Snapshot.defect_sq_le (h : Snapshot ν S z μ U) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (hu : Window u) (hv : Window v) :
    defect μ f g u v ^ 2 ≤ defect μ f f u v * defect μ g g u v := by
  apply sq_le_of_quadratic
  intro t
  rw [← defect_quadratic h.regular.products]
  exact h.defect_self_nonneg ((hf.smul_left (f := fun _ => t)).add hg) hu hv

theorem Sample.defect_self_nonneg (h : Sample ν S z μ Δ U) (hf : HasCompactSupport ⇑f)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f f u v :=
  h.snapshot.defect_self_nonneg hf hu hv

theorem Sample.defect_sq_le (h : Sample ν S z μ Δ U) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (hu : Window u) (hv : Window v) :
    defect μ f g u v ^ 2 ≤ defect μ f f u v * defect μ g g u v :=
  h.snapshot.defect_sq_le hf hg hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
