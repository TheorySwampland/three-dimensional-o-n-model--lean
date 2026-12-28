module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Perturb

/-! A separated local reading defines a bounded functional at every small
radius. Only the magnetic kernel is assumed conformal. The mixed kernel
enters through the single insertion at zero, the vanishing of the higher
special derivatives and their plane estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

/-- Spherical estimate (2), uniformly over finite magnetic words.
The plane used in the proof is fixed independently of all the words. -/
theorem sphereBound (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Analytic G c) (hz : VanishesAbove G Δ p c) (he : Estimates K G Δ p c) :
    SphereBound (magneticExtension K) G Δ p c := by
  obtain ⟨C, R, hC, hR, hb⟩ := clear_bound hc h hz he
  refine ⟨C, R, hC, hR, ?_⟩
  intro ρ hρ hr ι _ a u
  exact ClearBound.close hc h hρ (hb ρ hρ hr) a u

open NonGaussian Scaling QFTInfra.Field.CorrelationFunction

/-- Specialization to the original XY magnetic limit. No conformal law
for the unidentified insertion is used. -/
theorem sphereBound_of_conformal {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hm : IsConformalScalingLimit ν S z μ M W K Δ)
    (h : Analytic G c) (hz : VanishesAbove G Δ p c) (he : Estimates K G Δ p c) :
    SphereBound (magneticExtension K) G Δ p c :=
  sphereBound (magneticExtension_conformal hν hS hm) h hz he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
