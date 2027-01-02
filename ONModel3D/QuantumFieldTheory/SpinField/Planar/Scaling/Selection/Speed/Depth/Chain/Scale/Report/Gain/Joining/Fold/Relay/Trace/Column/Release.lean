module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Release
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Return the measured response of an original insertion without shifting its center or changing the scale of its physical truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

variable {hi : i ≤ n}
    (u : Marker.Row a hν h hi α Q lab E s x k Z G β σ H A₂ (g i))


open Recovery.Letter (Word)
open Relay.Record (original signal system)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open TreeJet (report)
open PowerSeries (coeff)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
local notation "d₀" => t.fee (Arm.test σ k j) j hj

variable {P₀ : ℝ}
local notation "S₀" => system h Q g

theorem release (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hH : 0 ≤ H) (hσ : 0 < σ)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (ha : Permit a m j σ H A₂ P₀) (hv : (B:ℝ)^i*r.val ≤ (width m:ℝ)^j)
    (V : Word A (j^2) → Direction)
    (ht : Epoch.Returns Q k V σ (1+a.u.l*H) (accuracy m σ P₀))
    (z : κ) :
    ∀ o ≤ k, |amount h hi Q lab E s x V z o -
      coeff o (Lag.observed S₀ B r.val ((h.outside hi u.fine u.child z).value) (signal h Q k σ V) i)| ≤ exp (-P₀*j) := by
  let O := observable h hi lab E s x z
  have he := ht (Certificate.accessible h) O (fun y =>
    (estimate u hH z y).trans ha.growth)
  have hd := reading (hj := hj) (t := t) u c hH hσ hs V z
  have hB : 0 < (B:ℝ) := F.ratio.property.trans_eq h.plan.ratio
  have hw := Raw.volume_le hB r.property (Nat.cast_pos.mpr (width_pos m)) hv
  intro o ho
  have ho' := Raw.reading (k := k) (j := j) (O := O) (F := original h Q V)
    (X := signal h Q k σ V) (Y := (h.outside hi u.fine u.child z).value) S₀ B r.val i hσ he hd o ho
  refine ho'.trans ((mul_le_mul_of_nonneg_right hw ?_).trans ha.paid)
  exact mul_nonneg (Real.exp_pos _).le
    (add_nonneg (Real.exp_pos _).le ((apply_nonneg ..).trans hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
