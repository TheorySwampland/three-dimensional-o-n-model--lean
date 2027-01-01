module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate

/-! The outer menu is jointly sensed with the insertion or a preceding
report. Only the first case uses a direct bottom reveal. Every inside
word can be passed to the next report on this same law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open scoped Classical

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] {m N j B n i L D k : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ) (P : Sensor A 0 L)
    {Q : Model (↥(domain m j) → A)} {a δ η : ℝ}

local notation "Y" => h.plan.panel h.interior P

theorem remote (z : κ) (w : (h.outside hi f g z).ι) :
    Located ((h.outside hi f g z).p w) (Y i).regionᶜ :=
  (h.rearBundle hi z w).uses.mono (Set.compl_subset_compl.mpr
    ((h.plan.before h.interior P hi).trans (Finset.coe_subset.mpr Layout.nested)))

variable [Nonempty A] (hD : TreeJet.Layout.budget m N ≤ D)
include hD

theorem assigned (hq : Transferable K D j k a δ η Q) (z : κ) (w : (h.inside hi f g z).ι) :
    Passage Q k a δ η (Y (i+1)).region (Y (i+1)).kernel ((h.inside hi f g z).p w) := by
  rw [h.plan.panel_next h.interior P hi]
  exact (h.plan.zone i hi).placed.passage h.interior hD hq (h.frontBundle hi z w)

theorem paired (z : κ) (w : (h.outside hi f g z).ι) :
    Survey.Sensed K (j^D) j ((((h.outside hi f g z).p w).join (Y i).kernel).prob) := by
  cases i with
  | zero =>
    have t := h.plan.zone 0 hi
    exact t.placed.first_join t.inserted hD (h.rearBundle hi z w)
  | succ i =>
    rw [h.plan.panel_next h.interior P (Nat.le_of_succ_le hi)]
    exact Entry.joined_sensed hD h.plan.start.large (h.rearBundle hi z w)
      ((h.plan.zone i (Nat.le_of_succ_le hi)).placed.previous (h.plan.zone _ hi).placed
        h.interior (h.plan.expand i))
      (Set.disjoint_left.mpr fun _ hx hy => hx (Layout.nested hy))

theorem stable (hq : StableLaw K D j k a δ η Q) (z : κ) (w : (h.outside hi f g z).ι) :
    Q.Faithful (((h.outside hi f g z).p w).join (Y i).kernel) k a δ η :=
  hq (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hD; omega))
    (h.paired hi f g P hD z w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
end
