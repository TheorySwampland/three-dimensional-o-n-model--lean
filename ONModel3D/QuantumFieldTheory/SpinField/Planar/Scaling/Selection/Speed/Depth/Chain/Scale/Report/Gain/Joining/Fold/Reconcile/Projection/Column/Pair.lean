module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Release
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Return the weighted comparison to the two original ordered magnetic
lists. The common transfer rate and the list length are fixed before
the observation index. -/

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
variable {W : (↥(box (extentBox m j)) → A) → Direction} {D₁ : ℕ}
    {V₁ : X → X → Word A (j^2) → Direction} {y : X}
    (hL : box (extentBox m j) ⊆ Layout.domain m j)
    {z : Fin o → Signal.Mark} {hz : ∀ i, (z i).1 ∈ box (extentBox m j)}
    (u : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j (Shift.word lab E s j x z hz) W)
    {z' : Fin o → Signal.Mark} {hz' : ∀ i, (z' i).1 ∈ box (extentBox m j)}
    (v : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j (Shift.word lab E s j x z' hz') W)
    {c₁ q δ : ℝ}

local notation "rate₀" => (B:ℝ)^3*a.a.r
local notation "growth₀" => Near.exponent B (Clock.base a.u 2)
local notation "I" => V₁ x y

include hL u v in
theorem pair (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hco : Consistent E s (-(j:ℤ))) (hn : o ≤ P)
    (hu : Lag.Band.span F*j ≤ n)
    (hv : (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hl : ((P:ℝ)+1)*p.low ≤ σ)
    (hp : σ ≤ p.decay/4) (hsm : Bundle.Small p P j) (hA : p.power+10 ≤ A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₁)
    (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hr : r.val ≤ B*(j:ℝ)^D₁) (hw : Payment d₀ p m j P B D₁ σ)
    (hbnd : Lag.Band.Rate rate₀ growth₀ (p.decay/4) (Lag.Band.span F) c₁ q)
    (hc₁ : 4*(8*σ) ≤ c₁)
    (hcost : exp (-1*j) + (1+Lag.Band.coefficient κ k q)*exp (-(c₁/2)*j) + exp (-1*j) ≤
      exp (-δ*j))
    (ht : Epoch.Returns Q₁ k I σ ((P:ℝ)*p.cap+1) (Record.accuracy m σ))
    (hc : ∀ i ≤ n, ∀ z q, q ≤ k →
      |coeff q ((S₁).column B r.val (signal h Q₁ k σ I) i z)| ≤ exp (4*σ*j)) :
    |(Layout.level F.ratio r n).val^3 *
      (coeff k (Lag.insertMarked lab E s j (List.ofFn z) V₁ x y) -
       coeff k (Lag.insertMarked lab E s j (List.ofFn z') V₁ x y))| ≤ exp (-δ*j) := by
  have h₁ := difference (t := t) (hj := hj) (a := a) (V := I) hL u v c
    hco hv hn hσ hσ₁ hl hp hsm hA hs hm ha hr hw hc
  have hlow : p.low ≤ σ :=
    (le_mul_of_one_le_left p.low_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hl
  have h₂ := release (t := t) (hj := hj) (a := a) hL u c hco hv hσ hlow hn hw V₁ y ht
  have h₃ := release (t := t) (hj := hj) (a := a) hL v c hco hv hσ hlow hn hw V₁ y ht
  rw [mul_sub]
  refine (three hbnd h₁ hu (by positivity) hc₁ ?_ h₂ h₃).trans hcost
  intro i hi b' q' hq
  exact (hc i hi.le b' q' hq).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
