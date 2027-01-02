module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Separate the full leg fields from one another and from the very first shifted cell. -/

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

def region (m N j : ℕ) (p : Site) (ρ τ r : Spacing) (x : Point 2) : Set Site :=
  ↑(field m N j p ρ τ r x)

include h hi in
theorem regions :
    Pairwise (fun u y : I => Disjoint (region m N j p ρ b.unit v (x₁ u))
      (region m N j p ρ b.unit v (x₁ y))) ∧
    ∀ u : I, Disjoint (region m N j p ρ b.unit v (x₁ u)) (↑(initial p j) : Set Site) := by
  constructor
  · intro u y huy
    have he := h.margin.outer z w u y huy
    have ht := (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 64 by norm_num) ρ.property.le).trans h.spread
    have hs : 4*ρ.val ≤ ε+ε := by linarith only [ht]
    exact Finset.disjoint_coe.mpr ((t).apart (lt_of_le_of_lt hs he))
  intro u
  exact Finset.disjoint_coe.mpr (((t).outside (w.val.val.outside u)).mono_right
    (((t).placed.initial_inside (t).inserted).trans Layout.nested))

theorem origin [Nonempty A] (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k a δ η Q) :
    Q.Faithful (((h.rear hi z w).read).join V) k a δ η :=
  hs (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hd; omega))
    ((t).placed.first_join (t).inserted hd (h.rearBundle hi z w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
