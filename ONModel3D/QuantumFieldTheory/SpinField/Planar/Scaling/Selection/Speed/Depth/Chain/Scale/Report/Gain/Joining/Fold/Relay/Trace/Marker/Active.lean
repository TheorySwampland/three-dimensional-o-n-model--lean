module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Terminal

/-! At each active position keep one and the same directly measured positive reading, before selecting coefficients at the requested radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Restore.Terminal (point_mem)
open Wedge (tolerance)
open Exchange.Cost (Rate)
open Relay.Layout (Placed domain Readout)
open Relay.Positive (divisor inner Distance)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m N j L k s B n₀ : ℕ}
    {K : Channel (width m) A} {t : Rate k} {ρ : Spacing}
    {α C ε γ η M Z H χ D A₀ : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {hc : Meet.Mixing.Interior K}
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A}
    {lab : Fin 2 → A → ℝ}

def Active (hc : Meet.Mixing.Interior K) (t : Rate k)
    (N n₀ : ℕ) (ρ : Spacing) (Q : Model (↥(domain m j) → A))
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (D A₀ : ℝ) : Prop :=
  ∀ a : Signal.Mark, n₀ ≤ a.2.1 → Distance m j a.2.1 →
    Placed m N j (TreeJet.Layout.diameter (inner ρ) a) a.1 →
    ∀ e : Placed m N j (TreeJet.Layout.diameter ρ a) a.1,
    let T := e.sample hc
    let V := Expense.pointKernel A ⟨a.1,point_mem e⟩
    let u := Exchange.Lift.read lab (divisor lab U s (-(j:ℤ)) x a.2.1) a.2.2
    let f := Positive.child K Q lab U x s t N ρ a
    (∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ D) →
      Positive.Leg Q T V ↑(TreeJet.Layout.outer m (j^N) (TreeJet.Layout.diameter ρ a) a.1)
        k 1 (exp ((t.cap+2)*j)) (exp (-A₀*j)) u f ∧
      (∀ o, testNorm k (t.s j) (f o) ≤ 6*t.B j) ∧
      ∀ o, coeff 0 (f o) = Q.average T V (fun i => coeff 0 (u i)) o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
