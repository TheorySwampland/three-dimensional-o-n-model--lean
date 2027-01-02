module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Measure
import Mathlib.Tactic.Positivity

/-! Restore the physical volume of one list after replacing its outer
marks and clipping the insertion. This uses the original vacuum
subtraction on the centered lattice box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s o : ℕ} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n 0 R ρ F b ε r}
    {α : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj

open TreeJet (report fare_reference)
attribute [local instance] Panel.finite
open PowerSeries (coeff)
open TreeJet (table Baseline Consistent)
open Survey (extentBox)
variable {V : Word A (j^2) → Direction} {hb : Baseline E s (-(j:ℤ))}
    {p : Exchange.Cost.Rate k}

local notation "Q₁" => table (U := E) (s := s) (n := -(j:ℤ)) hb (Layout.domain m j) x
local notation "S₁" => h.system Q₁ f g

variable {W : (↥(box (extentBox m j)) → A) → Direction} {D₁ : ℕ}
    {V₁ : X → X → Word A (j^2) → Direction} {y : X}
    (hL : box (extentBox m j) ⊆ Layout.domain m j)
    {z : Fin o → Signal.Mark} {hz : ∀ i, (z i).1 ∈ box (extentBox m j)}
    (u : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j (Shift.word lab E s j x z hz) W)

open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
open Meet.Reading (project)
open Relay.Record (original)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

theorem release (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hc : Consistent E s (-(j:ℤ))) (hr : (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j)
    (hσ : 0 < σ) (hl : p.low ≤ σ) (hn : o ≤ P)
    (hw : Payment d₀ p m j P B D₁ σ) (V₁ : X → X → Word A (j^2) → Direction) (y : X)
    (ht : Epoch.Returns Q₁ k (V₁ x y) σ ((P:ℝ)*p.cap+1) (Record.accuracy m σ)) :
    |(Layout.level F.ratio r n).val^3 * coeff k (Lag.insertMarked lab E s j (List.ofFn z) V₁ x y) -
      coeff k (Lag.observed S₁ B r.val (output hL u) (signal h Q₁ k σ (V₁ x y)) n)| ≤
        exp (-1*j) := by
  let O := Shift.word lab E s j x z hz ∘ project hL
  let I := V₁ x y
  have he := ht (Certificate.accessible h) O (fun a => u.bounded P hn (project hL a))
  have hy := (Forecast.replay hL u hc (smaller (h.plan.zone n le_rfl) hr)
    hσ hl (signal_guard (t := t) (a := a) (hj := hj) c hσ I)).trans (hw.weak o hn)
  have h₁ := Raw.reading (k := k) (j := j) (O := O) (F := original h Q₁ I)
    (X := signal h Q₁ k σ I) (Y := output hL u) S₁ B r.val n hσ he hy k le_rfl
  have hB : 0 < (B:ℝ) := F.ratio.property.trans_eq h.plan.ratio
  have hv : (B:ℝ)^n*r.val ≤ (width m:ℝ)^j := by rw [← h.plan.ratio]; exact hr
  have hv' := Raw.volume_le hB r.property (Nat.cast_pos.mpr (width_pos m)) hv
  have h₀ : box (j^2) ⊆ Layout.domain m j := Critical.Cut.box_subset (Raw.inserted h.plan.start)
  have hx : I ∘ crop (z := 0) (W := box (j^2)) (Certificate.accessible h) = I ∘ project h₀ := by
    funext a
    refine congrArg I ?_
    funext i
    exact congrArg a (Subtype.ext (zero_add _))
  have h₂ : coeff k (Lag.observed S₁ B r.val O (original h Q₁ I) n) =
      (Layout.level F.ratio r n).val^3 * coeff k (Lag.insertMarked lab E s j (List.ofFn z) V₁ x y) := by
    rw [Lag.observed,Lag.Cross.volume h.plan.ratio,PowerSeries.coeff_C_mul,original,hx]
    exact congrArg (fun z => (Layout.level F.ratio r n).val^3 * coeff k z)
      (calibrated_word hb hc z hz hL h₀ lab V₁ x y)
  rw [← h₂]
  exact h₁.trans ((mul_le_mul_of_nonneg_right hv' (by positivity)).trans hw.release)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
