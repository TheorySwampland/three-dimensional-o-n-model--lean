module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Grid

/-! The screened comparison uses only a common positive floor near one endpoint, compact fields, and the two projected prices. -/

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

def Bounds (F : Frame) (z : Site) (x : Point 2) (f g ω : Point 2 → ℝ)
    (u v a U W C : ℝ) (m : ℕ) : Prop :=
  |F.pair u v z g ω - F.pair u v z f ω| ≤ (C/W^m)*U^2*a^2 ∧
  (dist (F.position z) x ≤ 10 →
    |cov F f (leg F a u 0 f ω) (F.point (F.position z))| ≤ (C/W^m)*U^2)

def Target (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (O : Set (FieldLaw 2)) (b C : ℝ) (m N : ℕ) : Prop :=
  ∀ (F : Frame) (z : Site) (x : Point 2) (f g ω : Point 2 → ℝ) (u v a d U W : ℝ),
    F.ν = ν → 1 ≤ W → W ≤ 1 + ‖x‖ → 0 ≤ F.t → 0 < F.ρ → F.ρ + exp (-F.t) ≤ 2 →
    0 < d → 10^7*d ≤ 1 → 10^7*d ≤ ‖F.position z‖ → (N:ℝ) ≤ d*exp F.t → 0 < a →
    (∀ L : ℕ, exp F.t ≤ L → (L:ℝ) ≤ 4*W*exp F.t → law ν S (probeUnit ν S p) (mesh L) ∈ O) →
    ((∀ y, ‖y‖ ≤ W/4 → b ≤ f y) ∨ (∀ y, dist y x ≤ W/4 → b ≤ f y)) →
    CompactSource f → CompactSource g → 0 ≤ f → f ≤ g → (∀ y, 1 < dist y x → g y = f y) →
    Ends F z x f g ω u v a d U → Bounds F z x f g ω u v a U W C m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
