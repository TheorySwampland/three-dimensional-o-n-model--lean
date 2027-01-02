module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice

/-! Initial near-hole predictions on one and the same actual annulus. The two marked colors and the scalar insertion use the sensor already chosen for the longer passage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical Filter Real Reference TreeJet WordJet NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open Fold.Density.Pairing.Ring (actual)
open scoped Classical Topology

attribute [local instance] Trace.Ring.finite

variable {A : Type} [Fintype A] {m : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {ν : State}
    {ρ : ℝ}

def Predictions (Q : Model (↥S → A)) (Y : Trace.Ring A S)
    (k : ℕ) (r η H W Z : ℝ)
    (M : Fin 2 → (↥S → A) → Direction) (V : (↥S → A) → Direction) : Prop :=
  ∃ g f : Fin 2 → Y.Out → Direction,
    Trace.Trial Q k r η Y M g H ∧
    Trace.Trial Q k r η Y (fun i => M i * V) f H ∧
    (∀ i, Y.charge.mass k r (g i) ≤ W) ∧
    (∀ i, Y.charge.mass k r (f i) ≤ Z)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def Prepared (hν : IsFreeBoundaryState betaChi ν) (w : Expense.Price ν m ρ)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (mark : Fin 2 → A → ℝ) (N c P B k : ℕ) (θ τ ε M H : ℝ) : Prop :=
  ∃ L₀ ≥ 1, ∃ G ≥ (1:ℝ), ∀ μ ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ L ≥ L₀, ∀ π₀ : Sensor A 0 L, Covariant β (reader π₀) → Repeated L π₀.read →
    Relay.Restore.Passive hc π₀ (c*j) (TreeJet.Transfer.ring hν).choose →
    ∀ Q : Model (↥(domain m (c*j)) → A), Measured π₀ ν Q →
    Stage w hc β N (c*j) k L B (Arm.test θ k j) (exp (-μ*j)) Q →
    StableLaw K B (c*j) k (Arm.test θ k j) (Wedge.tolerance k) (exp (-μ*j)) Q →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {U : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {q : Letters A} {d : ℕ},
    Relay.Positive.Estimate ν mark q U s (-(j:ℤ)) x k j L d θ M →
    ∀ {V : Word A (j^2) → Direction}, Axial.Fixed β k V →
    ∀ z v : Site, d ≤ width m * width m^j → Merge.small P j v ≤ d →
    ∀ hz : z ∈ domain m (c*j),
    ∀ hv : StatisticalMechanics.move (z+v) (box (j^2)) ⊆ domain m (c*j),
    ∀ h : Placed m N (c*j) (Merge.small P j v) z,
    let X₀ := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V) ∘ crop hv)
    (∀ D : ℕ, j^(4*N+8) ≤ D → D ≤ width m * width m^j →
      Placed m N (c*j) D (z+v) →
      Relay.Trace.Reading hc Q π₀ N k D (z+v) (exp (H*j)) (exp (-(μ+θ)*j))
        (exp (ε/4*j)) X₀) →
    let u := Relay.Positive.divisor mark U s (-(j:ℤ)) x d
    let Z := exp (ε*j) * (leg ν (width L*Merge.small P j v) / leg ν (width L*d))
    Predictions Q (actual hc β π₀ h) k (Arm.test θ k j) (exp (-μ*j)) (exp (G*j))
      Z (Z * ((max ‖v‖ 1)^3)⁻¹) (fun i a => Exchange.Lift.read mark u i (a ⟨z,hz⟩)) X₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
