module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped

/-! Physical cutoff estimate for a unit field and unit angular scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Shrunk (F : Frame) (w : Window) (m : ℕ) (a d C K : ℝ) :=
  ∀ L c x, Range 1 1 L c x d →
    ∀ ω g, Shape 1 1 L c ω → Test 1 x g →
    ∀ ℓ ≥ (1000:ℝ), ℓ^2 ≤ 4*L → ‖c‖ ≤ ℓ/1000 → ‖x‖ ≤ ℓ/1000 →
      ∀ i, |read F w ω g i - read F (shrink w ℓ) ω g i| ≤ K*a^2*L^C/ℓ^m

def Compact (s : Scene hν hS hp) :=
  ∃ A₀ ≥ (1:ℝ), ∀ A ≥ A₀, ∃ η₀ > (0:ℝ),
    ∀ Y : Shell ν A s.initial.g, Y.η ≤ η₀ →
      ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
        ∀ m : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
          ∀ P ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
            ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ),
              N ≤ M → 5 ≤ d → Packet F (Eq.mp (congrArg (fun μ => Shell μ A s.initial.g) h) Y) w M a q P D l →
              Widths w s.initial.g Y.μ e d M → Drift F M a P D →
              Shelter.Visit ν S p O F w.f → Shrunk F w m a d C K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
