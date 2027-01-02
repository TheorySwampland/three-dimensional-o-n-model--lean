module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Quick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Assign
import Mathlib.Tactic.Positivity

/-! Use the first moment of the high-radius comparison at the actual
positions of one outside word. The first insertion and the later
annular records are tested by the same joint estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick

open Critical Finset WordJet PowerSeries Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Model StableLaw report)
open Recovery.Letter (Sensor)
open Relay.Layout (Readout mark batch)
open Real (exp)
open scoped Classical

attribute [local instance] Panel.finite

variable {A X κ : Type} [Fintype A] [Nonempty A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D L k l s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {δ σ χ D₀ H A₂ τ Z M η : ℝ}
    {Q : Model (↥(Layout.domain m j) → A)}
    {E : ℤ → Expansion ℕ A X} {x : X} {lab : Fin 2 → A → ℝ}
    {g₁ g₀ : Readout A ℝ m N j ρ} {f₁ f₀ : Readout A Direction m N j ρ}
    {hp : ‖p‖ ≤ width m}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n) (z : κ)
    (u : Relay.Positive.Terminal h hi hp Q lab E s x k 0 σ χ D₀ H A₂ τ g₁ g₀ f₁ f₀)

include u

local notation "v" => Layout.level F.ratio r i
local notation "a" => Arm.test σ k j

set_option maxHeartbeats 900000 in
theorem letter (w : (b.outer z).support) (hw : w.val.val.length ≤ l)
    (hr : Relay.Positive.Scale m j v) (hD : 1 ≤ D₀) (hσ : 0 < σ)
    (hc : 0 ≤ χ) (hh : χ ≤ 1) (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k a χ η Q) (hη : 0 ≤ η) (α : Sensor A 0 L)
    (f : (h.plan.panel h.interior α i).I → Direction) (hM : 0 ≤ M)
    (hf : ∀ y, testNorm k a (f y) ≤ M) :
    let Y := h.plan.panel h.interior α i
    let T := (h.rear hi z w).read
    let b₁ := batch p b.unit v f₁ w.val.val w.val.val.outer
    let b₀ := batch p b.unit v f₀ w.val.val w.val.val.outer
    testNorm k a (Q.law (report T b₁ * report Y.kernel f) -
      Q.law (report T b₀ * report Y.kernel f)) ≤ rate l D₀*(exp (-τ*j)+η)*M := by
  intro Y T b₁ b₀
  let c := fun y => mark p b.unit v (w.val.val.outer y) (w.val.val.label y)
  have hx (y) := (Flow.Pattern.inverted_high w.val y).2.le
  have hq := h.stable hi f₁ g₁ α hd hs z w
  exact word (T := Compare.sensor h hi z w) (Q := Q) (P := Y.kernel) (X := f)
    (E := exp (-τ*j)) (j := j) (σ := σ) (k := k)
    (fun y => f₁ (c y)) (fun y => f₀ (c y)) ((Fintype.card_fin _).trans_le hw)
    hD hσ hc hh (Real.exp_pos _).le hη
    (fun y => u.child.price _ (hx y) _) (fun y => u.raised.price _ (hx y) _)
    (fun y => u.moment hr (y := w.val.val.outer y) (hx y) (Restore.rear_mem b z w y)
      (w.val.val.label y)) hq hM hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick
