module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the original word variation to sum the actual annular leg errors on either terminal layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Finset WordJet PowerSeries Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Foundation (Point radius)
open TreeJet (Kernel Model StableLaw Located report report_independent)
open Relay.Layout (Readout mark batch field initial)
open Real (exp)
open scoped Classical

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {A κ : Type} [Fintype A] {m N j B n i D k l : ℕ}
    {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε e a M Z η δ H : ℝ}
    {Q : Model (↥(Layout.domain m j) → A)}
    {f : Readout A Direction m N j ρ} {g : Readout A ℝ m N j ρ}
    (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (w : (b.outer z).support)

local notation "v" => Layout.level F.ratio r i
local notation "U" => Layout.domain m j
local notation "t" => h.plan.zone i hi
local notation "V" => Layout.Placed.first (Layout.Zone.placed (h.plan.zone i hi)) (Layout.Zone.inserted (h.plan.zone i hi)) A
local notation "I" => Fin w.val.val.length
local notation "x₁" => w.val.val.outer
local notation "x₂" => w.val.val.label

def weight (b : Book κ) (z : κ) (w : (b.outer z).support) :=
  b.outer z w.val * (w.val.val.scale b.base)⁻¹

def raw (b : Book κ) (z : κ)
    (G : ↥(b.outer z).support → (↥U → A) → Direction) :=
  combine (weight b z) G

omit [Fintype A] in
theorem raw_bound (hb : ∀ s, (b.scheme s).Bounded l Z) (hM : 1 ≤ M)
    (G : ↥(b.outer z).support → (↥U → A) → Direction)
    (hg : ∀ w x, testNorm k 1 (G w x) ≤ M^w.val.val.length) (x : ↥U → A) :
    testNorm k 1 (raw b z G x) ≤ Z*M^l := by
  obtain ⟨hl,hw⟩ := Layout.length_rear hb z
  exact combine_bound hw (by positivity) (fun w x =>
    (hg w x).trans (pow_le_pow_right₀ hM (hl w))) x

theorem raw_sub (hb : ∀ s, (b.scheme s).Bounded l Z)
    (hM : 1 ≤ M) (hH : 0 ≤ H) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (G : ↥(b.outer z).support → (↥U → A) → Direction)
    (X : (↥(initial p j) → A) → Direction)
    (hg : ∀ w : (b.outer z).support,
      testNorm k a (Q.law (G w*report V X) -
        Q.law (report (h.rear hi z w).read
          (batch p b.unit v f w.val.val w.val.val.outer)*report V X)) ≤
          loss w.val.val.length M H δ η) :
    testNorm k a (Q.law (raw b z G*report V X) -
      Q.law ((h.outside hi f g z).value*report V X)) ≤ Z*loss l M H δ η := by
  obtain ⟨hl,hw⟩ := Layout.length_rear hb z
  exact combine_sub (F := G) (G := fun w => report (h.rear hi z w).read
    (batch p b.unit v f w.val.val w.val.val.outer)) (X := report V X)
    hw (by unfold loss; positivity) fun w =>
      (hg w).trans (loss_mono (hl w) hM hH hd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
