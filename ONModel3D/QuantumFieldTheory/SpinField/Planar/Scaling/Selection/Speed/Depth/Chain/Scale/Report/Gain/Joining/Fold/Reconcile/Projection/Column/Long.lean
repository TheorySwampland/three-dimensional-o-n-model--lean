module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay the long-arm estimate separately for each forecast. The
measured lower columns are used at their original levels. -/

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
open Real (exp exp_le_exp one_le_exp_iff)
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
    {t : Budget a.u k l 2 σ} {hj : 1 ≤ j}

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
local notation "X₁" => signal h Q₁ k σ V
variable {A₁ W : (↥(box (extentBox m j)) → A) → Direction}
    (hL : box (extentBox m j) ⊆ Layout.domain m j)
    (u : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j A₁ W)

attribute [local instance] Forecast.finite

variable {D₁ : ℕ}

theorem long (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hs : ((P:ℝ)+1)*p.low ≤ σ) (hn : o ≤ P)
    (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hr : r.val ≤ B*(j:ℝ)^D₁) (hw : Payment d₀ p m j P B D₁ σ)
    (hc : ∀ i ≤ n, ∀ z q, q ≤ k →
      |coeff q ((S₁).column B r.val X₁ i z)| ≤ exp (4*σ*j)) :
    Era.Estimate S₁ B r.val (output hL u) X₁ n k ((B:ℝ)^3*a.a.r)
      (exp (σ*j)*exp (4*σ*j)) := by
  have h₀ : 1 ≤ exp (σ*j) := one_le_exp_iff.mpr (mul_nonneg hσ.le (Nat.cast_nonneg _))
  have he : exp (σ*j) ≤ exp (2*j) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hσ₁]) (Nat.cast_nonneg _))
  have hp : ∀ i, ∀ hi : i ≤ n, ∀ z q, q ≤ k →
      |coeff q (Lag.observed (Record.system h Q₁ g) B r.val
        ((h.outside hi (f i) (g i) z).value) X₁ i)| ≤ exp (4*σ*j) := by
    intro i hi z q hq
    have hh := hc i hi z q hq
    rw [System.column,System.row,h.system_terminal Q₁ f g hi] at hh
    exact hh
  exact Era.Middle.bound (a := a) (hj := hj) (t := t) (h := h) (V := V) (g₁ := g) (v := u.first) c
    hσ le_rfl (lift_bundle hL u.packet) (fun _ hz => Set.disjoint_left.mp u.remote hz)
    h₀ (u.first_bound hn hs) hm ha hw.price he (hw.first r hr) hw.later hp k le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
