module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class

/-!
# Elimination of the invisible spin-two endpoint

The annular balance uses the three-point motion of two primaries at
energy three. Both orientations of the charge are read on the same
joint family and against the same physical reflection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Realization

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {n : ℕ → ℕ}
    {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {c : Part} (F : Realization P Δ B) {x : P.carrier}

theorem angular (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hx : Tier.Aligned F.symmetry.J c x) (hp : F.action.Primary 3 x)
    {U : Fin 3 → Fin 3 → P.carrier}
    (hu : Class.Spin.Multiplet F.action (Tier.sector F.action (P.quotient.space 3) 4 3) U) :
    Nonempty (Class.Angular ν z Δ B (reflected (P.quotient.source x))
      F.action (P.quotient.plane 1) x U) :=
  Class.Spin.angular_of_shift hS h F x hx hu fun i j =>
    F.shiftLimit (Tier.mem_sector.mp (hu.closed i j)).2.1 hp

theorem no_spin_two (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hv : LowerVacuum ν (magneticTests z))
    (hu : x ∈ P.quotient.space 3) (hx : Tier.Aligned F.symmetry.J c x)
    (hp : F.action.Primary 3 x) (hs : F.action.Spin 4 x) : False := by
  let Q := F.filtration
  have hpar := Class.parity (T := Q.level) (Q.system (m := 4) le_rfl (d := 3) le_rfl)
  obtain ⟨D,hD⟩ := Q.radial
  obtain ⟨U,hU,ht,_⟩ := Class.Spin.tensor hpar Q.law hD hu hx hp hs
  obtain ⟨T⟩ := F.angular hS h hx hp hU
  obtain ⟨a,ha,h₄,_⟩ := fourthAndTail P.free F.readings.twist
  have hz := T.zero P.free hS h F.readings.twist F.readings.growing
    (reflected_degree (P.quotient.mem_space.mp hu)) hv h₄ ha hU ht
  exact ((P.quotient_positive F.readings.twist F.readings.growing 1 one_pos).pos x hx.ne).ne' hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Realization
end
