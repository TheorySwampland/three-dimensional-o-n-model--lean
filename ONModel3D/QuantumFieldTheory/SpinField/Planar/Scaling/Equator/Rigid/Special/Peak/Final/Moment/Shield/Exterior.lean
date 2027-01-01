module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Uniform

/-! A cutoff common to a full positive ball gives the two readings needed for the curvature remainder. Inside the ball the charges coincide, whereas outside each field may use different observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Rigid.Special (primaryLaws)
open Stress.Fixed.Gap.Report (unit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℱ O : Set (FieldLaw 2)} {m N : ℕ} {b C W A r D : ℝ} {F : Frame}
    {x c : Point 2} {f g : Point 2 → ℝ}
variable {z : Site} {l K U ε : ℝ} {n : ℕ} {X Y : Observable}

def Exterior (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (O : Set (FieldLaw 2)) (b C W₀ : ℝ) (m N : ℕ) : Prop :=
  ∀ (F : Frame) (z : Site) (f g : Point 2 → ℝ) (l W : ℝ),
    F.ν = ν → W₀ ≤ W → 0 ≤ F.t → 0 < F.ρ → F.ρ + exp (-F.t) ≤ 2 →
    0 < l → 10^7*l ≤ 1 → 10^7*l ≤ ‖F.position z‖ → (N:ℝ) ≤ l*exp F.t →
    Visit ν S p O F W → (∀ y, ‖y‖ ≤ W/4 → b ≤ f y) →
    CompactSource f → CompactSource g → 0 ≤ f → f ≤ g → (∀ y, ‖y‖ ≤ W/4 → g y = f y) →
    (100*√W ≤ ‖F.position z‖ → Split F z f g l (C/W^m)) ∧
    (‖F.position z‖ ≤ 100*√W → ∀ (X Y : Observable) (U : ℝ),
      Paid (F.region 0 l) (F.site f) X U → Paid (F.region z l) (F.site f) Y U →
      Paid (F.region 0 l) (F.site g) X U → |cov F g X Y - cov F f X Y| ≤ C/W^m*U^2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
