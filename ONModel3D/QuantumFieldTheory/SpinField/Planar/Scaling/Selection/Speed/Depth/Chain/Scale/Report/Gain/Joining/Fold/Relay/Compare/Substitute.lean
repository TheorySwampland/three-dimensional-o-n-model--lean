module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Substitute both true terminal words on the signed layer against the same initial observation. -/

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

variable [Nonempty A] (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test e k j) χ (exp (-A₀*j)) Q)
    (he : 0 < e) (hH : 0 ≤ H) (hc : 0 ≤ χ)
    (Y : (↥(initial p j) → A) → Direction) (hZ : 0 ≤ Z)
    (hY : ∀ o, testNorm k (Arm.test e k j) (Y o) ≤ Z)

include hd hs he hH hc hZ hY

theorem fine_sub :
    testNorm k (Arm.test e k j)
      (Q.law (fine h hi z w lab E s x*report V Y) -
       Q.law (report ((h.rear hi z w).read) (batch p b.unit v f₁ w.val.val x₁)*report V Y)) ≤
      loss w.val.val.length M₁ Z χ (η₁*exp (e*j)) :=
  letter h hi z w hd hs he (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos _).le hc
    (fineSite h hi z w) (fun i => fineRead b v lab E s j x (x₂ i)) (child h hi z w u)
    Y hZ hY

theorem coarse_sub :
    testNorm k (Arm.test e k j)
      (Q.law (coarse h hi z w hp lab E s x*report V Y) -
       Q.law (report ((h.rear hi z w).read) (batch p b.unit v f₀ w.val.val x₁)*report V Y)) ≤
      loss w.val.val.length M₁ Z χ (η₁*exp (e*j)) :=
  letter h hi z w hd hs he (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos _).le hc
    (coarseSite h hi z w hp) (fun i => coarseRead b v₀ lab E s j x (x₁ i) (x₂ i))
    (raised h hi z w u) Y hZ hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
