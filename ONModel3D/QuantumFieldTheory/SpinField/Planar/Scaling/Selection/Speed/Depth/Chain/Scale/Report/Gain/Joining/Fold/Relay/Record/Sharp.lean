module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same terminal difference for the long-arm estimate and the measured short-arm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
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

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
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
    {hp : ‖p‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}

variable {hi : i ≤ n}
    (u : Row a hν h hi hp α Q lab E s x k 0 Z G β σ H A₂ τ (g i))


open Recovery.Letter (Word)

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

attribute [local instance] Panel.finite
local notation "Y₀" => h.plan.panel h.interior α
local notation "T₀" => ticket (a := a) t


variable {ψ δ₀ : ℝ}
local notation "v₀" => Subtype.val (Layout.level F.ratio r i)
local notation "U₀" => exp (4*σ*j)
local notation "rate₀" => (B:ℝ)^3*a.a.r

theorem Row.sharp (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : Schedule a t m d j G Z β H A₂ ψ δ₀)
    (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hv : (j:ℝ)^d ≤ v₀) (hr : r.val ≤ B*(j:ℝ)^d)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (ht : Relay.Positive.Scale m j (Layout.level F.ratio r i))
    (V : Word A (j^2) → Direction) (z : κ) :
    Lag.Band.Sharp S₀ (signal h Q k σ V) (u.output z true-u.output z false)
      B r.val i k j rate₀ (Near.exponent B (Clock.base a.u M)) (min τ 1) δ₀ := by
  have hB : 1 ≤ (B:ℝ) :=
    ((by norm_num : (1:ℝ) ≤ 32).trans h.plan.large).trans_eq h.plan.ratio
  have hρ : 0 ≤ (B:ℝ)^3*a.a.r :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) a.a.pos.le
  have hξ : (d₀).ξ ≤ exp (-min τ 1*j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_right τ 1).trans t.target)) (Nat.cast_nonneg _))
  obtain ⟨hh,h₀⟩ := u.geometric (t := t) (hj := hj) c hσ hm ha hz hG hβ hL hv hr V z
  have h₁ := u.marginal (t := t) (hj := hj) c hσ ha.precise hs ht z
  have hx (q : ℕ) := mul_le_mul_of_nonneg_right ha.long (pow_nonneg hρ q)
  refine ⟨hh.trans (hx i),?_⟩
  intro j' hj' b' o ho
  refine ⟨(h₀ j' hj' b' o ho).trans (hx _),?_⟩
  have hi' : i ≤ (d₀).m := hi.trans ((Nat.le_add_left n j).trans hm)
  exact Near.coefficient (c.route.shorten hi) h₁ hi' hj' hB hξ hσ rfl ha.near b' ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
