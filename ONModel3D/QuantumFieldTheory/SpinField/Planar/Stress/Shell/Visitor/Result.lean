module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Radius

/-!
# A physical lattice insertion with a common magnetic limit and shell bound

One choice of widths suffices for every magnetic order, moving separated
configuration, observation radius and polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

variable {a : ℕ → Spacing}

/-- Additional finite requirements can be imposed along the same diagonal. -/
theorem select_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a)
    {P : ℕ → ℕ → ℕ+ → Prop} (hp : Compatible a P) :
    ∃ (R : ℕ → ℕ+) (C : ℝ), Schedule Δ B z a R C ∧ Uniform ν z K Δ B a R ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᶠ k in atTop, P (u k) k (R k) := by
  have hc := accurate_compatible hν hS h B ha
  have hw : Compatible a (fun j k r => Accurate ν z K Δ B a j k r ∧ P j k r) := by
    intro j
    filter_upwards [hc j, hp j] with t h₁ h₂ using h₁.and h₂
  obtain ⟨R, C, hR, u, hu, hr⟩ := select hν hS h ht B ha hw
  exact ⟨R, C, hR, uniform_of_accurate hν hS h hu (hr.mono fun _ hk => hk.1),
    u, hu, hr.mono fun _ hk => hk.2⟩

theorem exists_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a) :
    ∃ R C, Schedule Δ B z a R C ∧ Uniform ν z K Δ B a R := by
  obtain ⟨R, C, hR, u, hu, he⟩ := select hν hS h ht B ha (accurate_compatible hν hS h B ha)
  exact ⟨R, C, hR, uniform_of_accurate hν hS h hu he⟩


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
