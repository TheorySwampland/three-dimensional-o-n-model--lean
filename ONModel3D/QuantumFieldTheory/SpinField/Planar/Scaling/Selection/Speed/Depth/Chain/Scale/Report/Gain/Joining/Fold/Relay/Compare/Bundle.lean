module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Substitute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Aggregate the two raw terminal templates using their common book and a single exterior variation bound. -/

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

open Restore.Terminal (point_mem parent_mem reserve parent_dist)
open Exchange.Lift (at_site)
open Relay.Positive (divisor)
open Layout (point height)
open TreeJet.Entry (sample)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : ℤ → Expansion ℕ A X} {s P : ℕ} {x : X} {lab : Fin 2 → A → ℝ}
    {g₁ g₀ : Readout A ℝ m N j ρ} {f₁ f₀ : Readout A Direction m N j ρ}
    {χ D₀ A₀ σ : ℝ} {hp : ‖p‖ ≤ width m}

local notation "v₀" => Restore.Terminal.parent m v
local notation "t₀" => (-(j:ℤ))
local notation "M₁" => exp (H*j)
local notation "η₁" => exp (-A₀*j)

variable [Fintype κ]
    (u : Relay.Positive.Terminal h hi hp Q lab E s x k P e χ D₀ H A₀ σ g₁ g₀ f₁ f₀)

include u

variable (hb : ∀ s, (b.scheme s).Bounded l Z) (hH : 0 ≤ H)
include hb hH

theorem aggregate (y : ↥U → A) :
    testNorm k 1 (raw b z (fun w => fine h hi z w lab E s x) y) ≤ Z*M₁^l ∧
    testNorm k 1 (raw b z (fun w => coarse h hi z w hp lab E s x) y) ≤ Z*M₁^l :=
  ⟨raw_bound z hb (Real.one_le_exp_iff.mpr (by positivity)) _ (fun w => fine_norm h hi z w u) y,
   raw_bound z hb (Real.one_le_exp_iff.mpr (by positivity)) _ (fun w => coarse_norm h hi z w u) y⟩

theorem substitute [Nonempty A] (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test e k j) χ η₁ Q)
    (he : 0 < e) (hc : 0 ≤ χ)
    (Y : (↥(initial p j) → A) → Direction) (hM : 0 ≤ M)
    (hY : ∀ o, testNorm k (Arm.test e k j) (Y o) ≤ M) :
    testNorm k (Arm.test e k j)
      (Q.law (raw b z (fun w => fine h hi z w lab E s x)*report V Y) -
       Q.law ((h.outside hi f₁ g₁ z).value*report V Y)) ≤
      Z*loss l M₁ M χ (η₁*exp (e*j)) ∧
    testNorm k (Arm.test e k j)
      (Q.law (raw b z (fun w => coarse h hi z w hp lab E s x)*report V Y) -
       Q.law ((h.outside hi f₀ g₀ z).value*report V Y)) ≤
      Z*loss l M₁ M χ (η₁*exp (e*j)) := by
  have h₁ : 1 ≤ M₁ := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 0 ≤ η₁*exp (e*j) := by positivity
  refine ⟨raw_sub h hi z hb h₁ hM hc h₂ _ Y ?_,raw_sub h hi z hb h₁ hM hc h₂ _ Y ?_⟩
  · exact fun w => fine_sub h hi z w u hd hs he hH hc Y hM hY
  exact fun w => coarse_sub h hi z w u hd hs he hH hc Y hM hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
