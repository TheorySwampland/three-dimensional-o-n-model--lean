module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scope

/-! The two additional estimates distinguishing small spatial support and screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}

def Extra (F : Frame) (w : Window) (a m K C η Z : ℝ) (P j : ℕ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    ∀ J, Suitable F 1 c J → ∀ i,
      let U := high K C ρ L c x
      let v := |readWeighted F w ω g J i|
      (∀ R ≥ U, (∀ z, J z ≠ 0 → ‖F.position z‖ ≤ R⁻¹) →
        v ≤ Z*a^2*U^P*R^(-η/2)) ∧
      (ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L → 20 ≤ min (depth x) L →
        v ≤ Z*a^2*U^P/min (depth x) L ^ j)

def Screened (s : Scene hν hS hp) (Y : Shell ν B G) (A α : ℝ) (n : ℕ) :=
  ∃ P : ℕ, ∀ j : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∃ Z ≥ (1:ℝ), ∃ N : ℝ, ∀ (F : Frame) (h : ν = F.ν) (w : Window)
      (M a q p D l m e E X K C β : ℝ), N ≤ M →
      Ready F (h ▸ Y) w M a q p D l m e A E X K C α β n →
      Shelter.Visit ν S₀ p₀ O F w.f → Extra F w a m K C Y.η Z P j

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
