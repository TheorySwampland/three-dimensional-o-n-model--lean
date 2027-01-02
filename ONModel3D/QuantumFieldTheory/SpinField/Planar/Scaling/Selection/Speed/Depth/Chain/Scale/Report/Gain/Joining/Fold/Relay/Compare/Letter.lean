module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Multiply unit-radius substitutions at the actual terminal sites against the first insertion report. -/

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

def sensor (u : I) :=
  ((t).foot (Flow.Pattern.inverted_high w.val u).2.le).sample h.interior

variable [Nonempty A]

theorem letter (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test e k j) δ η Q)
    (he : 0 < e) (hM : 1 ≤ M) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    {L : I → Type} [∀ u, Fintype (L u)]
    (T : ∀ u, Kernel (↥U → A) (L u)) (Y : ∀ u, L u → Direction)
    (hY : ∀ u, Relay.Positive.Leg Q (sensor h hi z w u) (T u)
      (region m N j p ρ b.unit v (x₁ u)) k 1 M η (Y u) (f (mark p b.unit v (x₁ u) (x₂ u))))
    (X : (↥(initial p j) → A) → Direction) (hH : 0 ≤ H)
    (hX : ∀ o, testNorm k (Arm.test e k j) (X o) ≤ H) :
    testNorm k (Arm.test e k j)
      (Q.law ((∏ u, report (T u) (Y u))*report V X) -
       Q.law (report ((h.rear hi z w).read) (batch p b.unit v f w.val.val x₁)*report V X)) ≤
      loss w.val.val.length M H δ (η*exp (e*j)) := by
  have hx := origin h hi z w hd hs
  have hu : Q.Faithful ((Kernel.independent (sensor h hi z w)).join V) k
      (Arm.test e k j) δ (η*exp (e*j)) := by
    intro u c hc ha
    exact (hx u c hc ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hη (Real.one_le_exp_iff.mpr (by positivity))) hc))
  have hb := regions h hi z w
  have hh : Located V ↑(initial p j) := Layout.read_uses _ _
  have ht := product hM (mul_nonneg hη (Real.exp_pos _).le) hδ
    (fun u => scale he (hY u)) hu hb.1 hb.2 hh hH hX
  rw [report_independent (sensor h hi z w)
    (fun u => f (mark p b.unit v (x₁ u) (x₂ u))),Fintype.card_fin] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
