module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Profile

/-! A single real coefficient for both colours and all exterior tests.
The size of the inner observable is measured by its first absolute
prediction in the finite free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open Thermal.Dose.Transport (magnet)
open Equator.Window.Ramp.Budget.Trial.Relay (Covariant)

def Vector (D : Fin 2 → Observable) : Prop :=
  Covariant (fun σ => WithLp.toLp 2 (fun i => D i σ))

theorem Vector.scalar {X : Observable} (hX : IsScalarProbe X) :
    Vector (fun i σ => X σ * (σ 0).val i) := by
  intro U σ
  have he : X (rotateConfig U σ) = X σ := hX.orthogonal U σ _ (fun _ => rfl)
  change X (rotateConfig U σ) • (U (σ 0).val) = U (X σ • (σ 0).val)
  rw [he, map_smul]

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (C κ : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ L : ℝ, 0 ≤ L → ∀ D : Fin 2 → Observable, Vector D →
    (∀ i, IsBoundedObservable (D i)) → (∀ i, DependsOn (D i) (box l : Set Site)) →
    (∀ i, prediction (D i) l ≤ L) →
    ∃ b : ℝ, |b| ≤ C * L / magnet ν l ∧ ∀ R : ℕ, C * l ≤ R →
      ∀ i : Fin 2, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box (R-1) : Set Site)ᶜ → ∀ B : ℝ, (∀ σ, |F σ| ≤ B) →
      |∫ σ, (D i σ - b * (σ 0).val i) * F σ ∂ν.toMeasure| ≤
        C * L * (magnet ν R / magnet ν l) * ((l:ℝ)/R)^κ * B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
