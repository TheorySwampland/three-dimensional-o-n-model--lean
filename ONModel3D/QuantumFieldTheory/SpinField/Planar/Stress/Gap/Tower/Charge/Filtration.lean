module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Filtration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Span

/-! # The charge filtration of the reflected quotient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι} {m : ℕ}
    {τ : Fin 3 × Fin 3 → ι} {θ : ι → ι} {σ : Fin 2 → ι}
    {Δ B C : ℝ} {L : ℕ → ℕ+}

open Grading (Action)
open Tier.Ward (Velocity Filtration)
open Shell.Visitor (Schedule)

theorem Adjoins.filtration {ρ : P.carrier → ι} {A : Action P.carrier}
    (ha : Adjoins H τ ρ A)
    (R : Readings P) (S : Symmetry P) (hc : ClosedSecant P)
    (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (hs : Schedule Δ B z (mesh ∘ n) L C)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress R.growing hs (Insertion.pair s)).X)
    (he : Empty H τ) (ht : Total H τ) (hT : StressLaw H τ) :
    Filtration R S A := by
  have h := ha.acts R hH hρ
  exact ⟨ha.degree R.twist R.growing hH hρ hθ hs hτ,
    h.covariant S hH hρ hs hτ,
    h.balanced P.free R.growing hH ht R.swap,
    h.bracket R.growing hs hH hτ ha he hT, hc.complete R⟩

/-- All readings refer to one sequence of lattice representatives.
The point label is defined on the entire real span before projection. -/
structure Realization (P : System ν z n E) (Δ B : ℝ) where
  readings : Readings P
  symmetry : Symmetry P
  secant : ClosedSecant P
  action : Action P.carrier
  radius : ℕ → ℕ+
  bound : ℝ
  schedule : Schedule Δ B z (mesh ∘ n) radius bound
  matched : Magnetic.Matched ν z Δ B n radius
  Label : Type
  source : Label → PointSource n
  kernel : PointSource.Collection Label
  point : E → Label
  spin : Fin 2 → Label
  stress : Fin 3 × Fin 3 → Label
  mirror : Label → Label
  degree : ∀ a, ∃ p : ℝ, (source a).Degree p
  joint : PointSource.Joint ν source kernel
  point_eq : ∀ x, (source (point x)).X = (P.source x).X
  spin_eq : ∀ i, (source (spin i)).X = (PointSource.spin z n i).X
  stress_eq : ∀ s, (source (stress s)).X =
    (PointSource.stress readings.growing schedule (Insertion.pair s)).X
  mirror_eq : ∀ a j, (source (mirror a)).X j = flip ((source a).X j)
  empty : Empty kernel stress
  total : Total kernel stress
  magnetic : Magnetic kernel stress spin Δ
  tensor : StressLaw kernel stress
  adjoins : Adjoins kernel stress (fun x : P.carrier => point x) action

theorem Realization.filtration (F : Realization P Δ B) :
    Filtration F.readings F.symmetry F.action :=
  F.adjoins.filtration F.readings F.symmetry F.secant F.joint (fun x => F.point_eq x)
    F.mirror_eq F.schedule F.stress_eq F.empty F.total F.tensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
