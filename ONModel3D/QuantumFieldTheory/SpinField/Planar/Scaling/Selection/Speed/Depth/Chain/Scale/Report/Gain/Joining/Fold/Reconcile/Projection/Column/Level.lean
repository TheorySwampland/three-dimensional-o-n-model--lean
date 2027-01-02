module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Long

/-! At a live physical level, the original measured columns bound
every lower entry of the same system used for the two forecasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay.Record (Row signal)
open Relay.Epoch.Physical (Sample)
open Lag.Axis (scale field)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ n₀ D d l k P s t₀ : ℕ} {R ρ : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C b₀ ε G Z D₀ σ β H A₂ τ ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k 2 2 σ}

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}


open PowerSeries (coeff)
open TreeJet (Consistent)
variable {x y : X} {lab : Fin 2 → A → ℝ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}
    {α : Sensor A 0 L} {hU : Baseline U s (-(j:ℤ))}
    {q₁ q₀ : Letters A} {hj : 1 ≤ j}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {h : Context K N j B n 0 R ρ F b ε (scale F (0+n*F.long) j)}

local notation "r₀" => scale F (0+n*F.long) j
local notation "Q₀" => table (U := U) (s := s) (n := -(j:ℤ)) hU (Layout.domain m j) x
local notation "d₀" => t.fee (Arm.test σ k j) j hj
open Flow.Mark.Group (pattern)
open Lag.Axis (list)
open Relay.Positive (inner)
variable {p : Exchange.Cost.Rate k} {n₁ : ℕ} {ρ₁ : Spacing} {c₁ q δ : ℝ}
local notation "rate₀" => (B:ℝ)^3*a.a.r
local notation "growth₀" => Near.exponent B (Clock.base a.u 2)
local notation "P₀" => Lag.Cross.length b
local notation "r₁" => scale F 0 j

theorem level (c : Era.Certified (U := U) (s := s) a t hν h α e hU lab V x d D n₀ P
      θ Z G β H A₂ τ q₁ q₀ hj)
    (hco : Consistent U s (-(j:ℤ))) (hρ : 64*ρ₁.val ≤ R.val)
    (hcal : Shift.Calibrated (j := j) h.interior hU lab x p n₁ P₀ (inner ρ₁))
    (hu : Lag.Band.span F*j ≤ n) (hcut : Lag.Band.Cut F d j 0 n)
    (ha : Era.Schedule a t m d j G Z H A₂) (hw : Payment d₀ p m j P₀ B d σ)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hl : ((P₀:ℝ)+1)*p.low ≤ σ)
    (hgap : σ ≤ p.decay/4) (hA : p.power+10 ≤ A₂)
    (hbnd : Lag.Band.Rate rate₀ growth₀ (p.decay/4) (Lag.Band.span F) c₁ q)
    (hc₁ : 4*(8*σ) ≤ c₁)
    (hcost : exp (-1*j) + (1+Lag.Band.coefficient κ k q)*exp (-(c₁/2)*j) + exp (-1*j) ≤
      exp (-δ*j))
    (hy : ‖y‖ ≤ 1)
    (ht : Epoch.Returns Q₀ k (V s j x y) σ ((P₀:ℝ)*p.cap+1) (Record.accuracy m σ))
    (a₁ : Group3) (z : κ) (w₁ : (b.outer z).support)
    (hD : Shift.Margin m j n₁ ρ₁ (leg b.unit r₁ (pattern a₁ (Flow.Pattern.inverted w₁.val)))) :
    let v := Flow.Pattern.inverted w₁.val
    let f := fun u => coeff k (Lag.insertMarked lab U s j u (V s j) x y)
    |(r₁).val^3 * (f ((list b.unit r₁ v).map (Cubic.turnMark a₁)) -
      f (list b.unit r₁ (pattern a₁ v)))| ≤ exp (-δ*j) := by
  have hm : j+n ≤ 2*j := by have := hcut.length; omega
  have hr : (r₀).val ≤ B*(j:ℝ)^d := by rw [← h.plan.ratio]; exact hcut.stop.le
  have htop : (Layout.level F.ratio r₀ n).val ≤ (width m:ℝ)^j := by
    have h₀ := c.volume n le_rfl
    rw [← h.plan.ratio] at h₀
    exact h₀
  have hd := (c.levels y hy).bound (c.control y hy).1 ha.absorb
  rw [← Lag.Axis.spread F 0 j n] at hD ⊢
  exact line (t := t) (hj := hj) (a := a) (V₁ := V s j) (y := y) c.measured hco hρ hcal hu htop
    hσ hσ₁ hl hgap hA c.evidence.outer hm ha.timely hr hw hbnd hc₁ hcost ht hd a₁ w₁.val hD
    (Lag.Cross.length_le b z w₁) (h.right z w₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
