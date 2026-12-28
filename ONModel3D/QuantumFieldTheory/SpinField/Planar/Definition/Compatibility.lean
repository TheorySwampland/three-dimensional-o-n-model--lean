module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.OsterwalderSchrader.Multiplet
public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.Wightman.Multiplet
public import ONModel3D.QuantumFieldTheory.Infrastructure.Reconstruction.WickRotation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition.Classification

/-!
# Joint distributions and the spin field reconstruction

The two formulations use the same tests, moment laws and Wightman distributions.
The operator realization below keeps the same Hilbert space, domain and vacuum.
-/

@[expose] public section
namespace QFTInfra.Axiom

open QFTInfra.Field.CorrelationFunction

variable {d : ℕ} {Label : Type*}

namespace OsterwalderSchrader

theorem isOSMultiplet_iff_legacy (S : JointDistribution d Label) :
    IsOSMultiplet S ↔ QFTInfra.OsterwalderSchraderAxiom.IsOSMultiplet S :=
  ⟨fun h => ⟨h.normalized, h.reality, h.growth, h.euclidean, h.positive, h.symmetric, h.cluster⟩,
   fun h => ⟨h.normalized, h.reality, h.growth, h.euclidean, h.positive, h.symmetric, h.cluster⟩⟩

end OsterwalderSchrader

namespace Wightman

theorem hasCommonVacuum_iff_legacy (W : JointDistribution d Label) :
    HasCommonVacuum W ↔ QFTInfra.WightmanAxiom.HasCommonVacuum W := by
  constructor <;> rintro ⟨H, A, B, C, J, h, hreal, hloc, hrep⟩ <;>
    exact ⟨H, A, B, C, ⟨J.domain, J.vacuum, J.act, J.adjoint⟩,
      ⟨h.unit, h.dense, h.cyclic, h.involutive, h.continuous, h.adjoint⟩, hreal, hloc, hrep⟩

theorem isWightmanMultiplet_iff_legacy (W : JointDistribution d Label) :
    IsWightmanMultiplet W ↔ QFTInfra.WightmanAxiom.IsWightmanMultiplet W :=
  ⟨fun h => ⟨h.normalized, h.hermitian, h.growth, h.translation, h.lorentz, h.positive,
      h.locality, h.cluster, h.spectral, (hasCommonVacuum_iff_legacy W).mp h.vacuum⟩,
   fun h => ⟨h.normalized, h.hermitian, h.growth, h.translation, h.lorentz, h.positive,
      h.locality, h.cluster, h.spectral, (hasCommonVacuum_iff_legacy W).mpr h.vacuum⟩⟩

end Wightman
end QFTInfra.Axiom

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open QFTInfra.Field.CorrelationFunction
open QFTInfra.Axiom.OsterwalderSchrader QFTInfra.Axiom.Wightman
open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+}

namespace Multiplet

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Reconstruction.WickRotation
open Interaction (changedLaw)

/-- A common forward-tube kernel for each component word, with the Euclidean
pairing on tests flat on diagonals and the boundary value on all tests. -/
def IsJointWickPair (S : MomentFamily N) (W : JointDistribution 2 (Fin N)) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N), ∃ F : ComplexConfig 2 n → ℂ,
    DifferentiableOn ℂ F (forwardTube 2 n) ∧
    (∀ K : Set (Config 2 n), IsCompact K → K ⊆ {y | ForwardDirection y} →
      ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ x y : Config 2 n, y ∈ K →
        ‖F (approach x y 1)‖ ≤ C * (1 + ‖x‖) ^ p) ∧
    HasBoundaryValue F (W n l) ∧
    ∀ f : ZeroTest 2 n,
      Integrable (fun x => F (wickRotate x) * f.val x) ∧
      S n l f.val = ∫ x : Config 2 n, F (wickRotate x) * f.val x

/-- Joint reconstruction of the centered multiplet in the common distribution space. -/
def Reconstructs (μ : FieldLaw N) (S : MomentFamily N)
    (W : JointDistribution 2 (Fin N)) : Prop :=
  RepresentsMoments μ S ∧ IsOSMultiplet S ∧ IsJointWickPair S W ∧
    IsWightmanMultiplet W ∧ ∀ i : Fin N, W 1 (fun _ => i) = 0

/-- The same limiting unit ratio scales every joint reconstruction of the competing law. -/
def ClassifiesNonzeroLimits (ν : ProbabilityMeasure (SpinConfiguration N))
    (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N)
    (μ : FieldLaw N) (W : JointDistribution 2 (Fin N)) : Prop :=
  ∀ (a : ℕ → Spacing) (w : Spacing → Spacing) (η : FieldLaw N), Vanishing a →
    Tendsto (changedLaw ν z F a w) atTop (𝓝 η) →
    η.toMeasure ≠ Measure.dirac (0 : Field N) →
    ∃ c : Spacing,
      Tendsto (fun j => (w (a j)).val / (z (a j)).val) atTop (𝓝 c.val) ∧
      (∀ b : Spacing, η = μ.map (fun ω => b.val • ω) ↔ b = c) ∧
      (∃ T V, Reconstructs η T V) ∧
      ∀ T V, Reconstructs η T V →
        ∀ n l f, V n l f = (c.val : ℂ) ^ n * W n l f

end Multiplet

theorem isJointWickPair_iff_legacy (S : MomentFamily N) (W : JointDistribution 2 (Fin N)) :
    Multiplet.IsJointWickPair S W ↔ IsJointWickPair S W := Iff.rfl

namespace Interaction

theorem reconstructs_iff_legacy (μ : FieldLaw N) (S : MomentFamily N)
    (W : JointDistribution 2 (Fin N)) :
    Multiplet.Reconstructs μ S W ↔ Reconstructs μ S W :=
  and_congr Iff.rfl <| and_congr (isOSMultiplet_iff_legacy S) <|
    and_congr (isJointWickPair_iff_legacy S W) <|
      and_congr (isWightmanMultiplet_iff_legacy W) Iff.rfl

theorem classification_iff_legacy (ν : ProbabilityMeasure (SpinConfiguration N))
    (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N)
    (μ : FieldLaw N) (W : JointDistribution 2 (Fin N)) :
    Multiplet.ClassifiesNonzeroLimits ν z F μ W ↔ ClassifiesNonzeroLimits ν z F μ W := by
  unfold Multiplet.ClassifiesNonzeroLimits ClassifiesNonzeroLimits
  simp only [reconstructs_iff_legacy]

end Interaction
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
