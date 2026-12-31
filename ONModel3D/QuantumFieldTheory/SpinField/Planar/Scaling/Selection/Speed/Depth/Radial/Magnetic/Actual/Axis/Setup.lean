module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Direction

/-! A fixed-law trajectory on the entire integer time axis. Use one formal
variable along a chosen detector direction. The constant term is included in the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


abbrev State := v.U.Sym v.fixed
abbrev Test := regular v.fixed
abbrev Potential := Series Unit (State v)
abbrev Law := Series Unit (Dual ℝ (Test v))
abbrev Kernel := Series Unit (Test v) → (Unit →₀ ℕ) → Module.End ℝ (Test v)

def growth (γ : ℝ) (j : ℤ) := Real.exp (γ * |(j:ℝ)|)

def Bounded (h : ℤ → State v) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ j,
    Moment.size v.fixed k p (h j).val.val ≤ C * growth γ j

def Priced (g : ℤ → Dual ℝ (Test v)) : Prop :=
  ∃ k p : ℕ, 2 ≤ p ∧ ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ j f,
    |g j f| ≤ C * growth γ j * Moment.size v.fixed k p f.val

def advance (T : Kernel v) : Potential v → Potential v :=
  Letter.Center.Test.motion v.homogeneous (v.U.I v.fixed) (v.U.C v.estimates) T

def prior (T : Kernel v) (h : Potential v) (g : Law v) : Law v :=
  lift (fun d => Dual.transpose (T (linear (v.U.I v.fixed) h) d)) g

structure Solution (T : Kernel v) (H : ℤ → Potential v) (G : ℤ → Law v) : Prop where
  predicts : Letter.Center.Test.Predicts v.estimates T
  origin : ∀ j, term 0 (H j) = 0
  initial : ∀ j, term 0 (G j) = average v.fixed
  unit : ∀ j d, d ≠ 0 → term d (G j) (unitTest v.estimates) = 0
  forward : ∀ j, H (j+1) = advance v T (H j)
  backward : ∀ j, G j = prior v T (H j) (G (j+1))
  bound : ∀ d, Bounded v (fun j => term d (H j))
  price : ∀ d, d ≠ 0 → Priced v (fun j => term d (G j))

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Basis ι ℝ X) (D : Detector A X)

def Calibrated (G : ℤ → Law v) (y : ι → ℝ) : Prop :=
  ∀ n : ℕ, ∀ i, MvPowerSeries.coeff (Finsupp.single () (n+1))
    (Letter.column b D _ (Letter.Center.Test.words v.estimates (G 0)) i) =
      if n = 0 then y i else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
