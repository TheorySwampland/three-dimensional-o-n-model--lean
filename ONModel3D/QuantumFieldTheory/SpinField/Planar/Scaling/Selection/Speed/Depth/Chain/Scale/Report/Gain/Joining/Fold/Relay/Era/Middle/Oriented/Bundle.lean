module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bundle

/-! Use the two larger supports of a directed reference in the very same joint stability estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Relay.Layout (Context domain height level)
open scoped Classical

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] {m N j B n i L D k : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (P : Sensor A 0 L)
    {Q : Model (↥(domain m j) → A)} {a δ η : ℝ}

variable {I : Type} [Fintype I] {T : Kernel (↥(domain m j) → A) I}
    {U : Set Site} {j₀ : ℕ}

local notation "Y" => h.plan.panel h.interior P
local notation "Z" => TreeJet.Layout.outer m (j^N) (Relay.Layout.height R (Relay.Layout.level F.ratio r i)) p


variable [Nonempty A]
include hi

theorem paired_cost (hD : TreeJet.Layout.budget m N ≤ D)
    (hq : StableLaw K D j k a δ η Q) (hN : 2 ≤ N) (hj : 2 ≤ j)
    (u : Entry.Bundle K j (2*Entry.cost 2 j) U T) (hz : U ⊆ (Z : Set Site)ᶜ) :
    Located T (Y i).regionᶜ ∧ Q.Faithful (T.join (Y i).kernel) k a δ η ∧
      Q.Faithful T k a δ η := by
  have ht : 2*Entry.cost 2 j ≤ j*Entry.cost N j := by
    apply Nat.mul_le_mul hj
    unfold Entry.cost
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have v := u.mono hz ht
  have he : j ≤ D*j := Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hD; omega)
  exact ⟨v.uses.mono (Set.compl_subset_compl.mpr
    ((h.plan.before h.interior P hi).trans (Finset.coe_subset.mpr Relay.Layout.nested))),
    hq he (paired h hi P hD v),
    hq he (v.sensed.widen ((Nat.le_add_right ..).trans (Entry.paired hD h.plan.start.large)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
