module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Quick.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Apply the actual small terminal moment at the last wall to the same signed measurement. -/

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
open Clock (start)

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

attribute [local instance] Panel.finite
local notation "Y₀" => h.plan.panel h.interior α
local notation "a₀" => a.u.H*(6*D₀)^a.u.l


local notation "K₀" => 2*Quick.price a.u.l a.u.H D₀

theorem Row.marginal (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hA : 1 ≤ A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (hv : Relay.Positive.Scale m j (Layout.level F.ratio r i)) (z : κ) :
    Near.Price S₀ d₀ (Y₀ i) (u.output z true-u.output z false)
      (K₀*exp (-(min τ 1)*j)) (a₀+a₀) := by
  refine ⟨u.guard (hj := hj) (t := t) c z,?_⟩
  intro M hM f hf
  have hm := Quick.bound h hi z u.measured hv a.u.height hσ (Layout.precision_pos a.u).le
    (Certificate.small d₀) a.u.budget c.budget hs (Real.exp_pos _).le α f hM hf
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left τ 1)) (Nat.cast_nonneg (α := ℝ) j))
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ((min_le_right τ 1).trans hA)) (Nat.cast_nonneg (α := ℝ) j))
  exact hm.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) (Quick.price_nonneg ..)) hM).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
