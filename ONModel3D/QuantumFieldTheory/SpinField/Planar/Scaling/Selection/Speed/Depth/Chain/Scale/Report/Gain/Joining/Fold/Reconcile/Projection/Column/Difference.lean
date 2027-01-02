module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Join the two separate geometric bounds to the small terminal
expectation from the common parent. No change of the inner column or
of the transfer system is needed. -/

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
open Real (exp exp_le_exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 6144
set_option maxHeartbeats 4600000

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
variable {A₁ A₃ W : (↥(box (extentBox m j)) → A) → Direction}
    (hL : box (extentBox m j) ⊆ Layout.domain m j)
    (u : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j A₁ W)
    (v : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j A₃ W)

attribute [local instance] Forecast.finite

variable {D₁ : ℕ}
local notation "rate₀" => (B:ℝ)^3*a.a.r
local notation "growth₀" => Near.exponent B (Clock.base a.u 2)

theorem difference (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hco : Consistent E s (-(j:ℤ))) (hv : (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j)
    (hn : o ≤ P) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hl : ((P:ℝ)+1)*p.low ≤ σ)
    (hp : σ ≤ p.decay/4) (hsm : Bundle.Small p P j) (hA : p.power+10 ≤ A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₁)
    (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hr : r.val ≤ B*(j:ℝ)^D₁) (hw : Payment d₀ p m j P B D₁ σ)
    (hc : ∀ i ≤ n, ∀ z q, q ≤ k →
      |coeff q ((S₁).column B r.val X₁ i z)| ≤ exp (4*σ*j)) :
    Lag.Band.Sharp S₁ X₁ (output hL u-output hL v) B r.val n k j rate₀ growth₀
      (p.decay/4) (8*σ) := by
  have hP := panel_price (a := a) (t := t) (hj := hj) hL u v c hco hv hσ hl hn hp hsm hA hs
  have hu := long (a := a) (t := t) (hj := hj) (V := V)
    hL u c hσ hσ₁ hl hn hm ha hr hw hc
  have hw' := long (a := a) (t := t) (hj := hj) (V := V)
    hL v c hσ hσ₁ hl hn hm ha hr hw hc
  have hB : 1 ≤ (B:ℝ) :=
    ((by norm_num : (1:ℝ) ≤ 32).trans h.plan.large).trans_eq h.plan.ratio
  have hρ : 0 ≤ rate₀ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) a.a.pos.le
  have hξ : (d₀).ξ ≤ exp (-(p.decay/4)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (show p.decay/4 ≤ t.M by linarith only [p.small,t.target])) (Nat.cast_nonneg _))
  exact sharp (S := S₁) (d := d₀) (X := X₁) (j := j) (n := n) (ε := 8*σ)
    (O := output hL u) (O' := output hL v) (K := 4) (τ := p.decay/4)
    c.route hu hw' hP hρ hw.long ((Nat.le_add_left n j).trans hm) hB hξ
    hσ rfl hw.near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
