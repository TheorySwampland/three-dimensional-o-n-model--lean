module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Silent

/-! # Absence of magnetic poles for endpoint tower primaries -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole

open Critical NonGaussian Scaling MeasureTheory
open Critical.Interaction QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Tower.Charge (Realization)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {Δ B d : ℝ} {m : ℕ} {x : P.carrier}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- Every principal coefficient vanishes when an elementary spin
approaches a primary at one of the free endpoints. -/
theorem collision (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3)
    (hp : F.action.Primary d x) (hs : F.action.Spin m x) (he : Endpoint m d) :
    Tower.Charge.Chart.CollisionTest F x := by
  apply Tower.Charge.Chart.collision F hp
  intro i
  obtain ⟨H,_,_,_,φ,hφ⟩ := Physical.realized F i
  exact ⟨H,inferInstance,inferInstance,φ,hφ,
    magnetic_limit F P.free hS h F.readings.twist hφ he ⟨hx,hp,hs⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole
end
