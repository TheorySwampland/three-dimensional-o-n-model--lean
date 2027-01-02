module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join

/-! Lift the exterior report to the larger observation domain and join it with the genuine preceding panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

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

attribute [local instance] Entry.Bundle.finite

def enlarged (u : Entry.Bundle K j₀ (j₀ * Entry.cost 1 j₀) U T)
    (hj : j₀ ≤ j) (hN : 1 ≤ N) (hl : 1 ≤ j) :
    Entry.Bundle K j (j * Entry.cost N j) U T := by
  have hv : Entry.cost 1 j₀ ≤ Entry.cost N j := by
    unfold Entry.cost
    exact (Nat.pow_le_pow_left hj _).trans (Nat.pow_le_pow_right hl
      (Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hN) 1)))
  exact {
    ι := u.ι
    item := u.item
    depth := fun z => (u.depth z).trans hj
    card := u.card.trans (Nat.mul_le_mul hj hv)
    within := u.within
    localize := u.localize
    separate := u.separate
    index := u.index
    product := u.product }

variable [Nonempty A]
include hi

theorem paired (hD : TreeJet.Layout.budget m N ≤ D)
    (u : Entry.Bundle K j (j * Entry.cost N j) (Z : Set Site)ᶜ T) :
    Survey.Sensed K (j^D) j (T.join (Y i).kernel).prob := by
  cases i with
  | zero =>
    have v := h.plan.zone 0 hi
    exact v.placed.first_join v.inserted hD u
  | succ i =>
    rw [h.plan.panel_next h.interior P (Nat.le_of_succ_le hi)]
    exact Entry.joined_sensed hD h.plan.start.large u
      ((h.plan.zone i (Nat.le_of_succ_le hi)).placed.previous (h.plan.zone _ hi).placed
        h.interior (h.plan.expand i))
      (Set.disjoint_left.mpr fun _ hx hy => hx (Relay.Layout.nested hy))

theorem stable (hD : TreeJet.Layout.budget m N ≤ D)
    (hq : StableLaw K D j k a δ η Q) (hj : j₀ ≤ j)
    (u : Entry.Bundle K j₀ (j₀ * Entry.cost 1 j₀) U T) (hz : U ⊆ (Z : Set Site)ᶜ) :
    Located T (Y i).regionᶜ ∧ Q.Faithful (T.join (Y i).kernel) k a δ η := by
  have hj' : 1 ≤ j := by
    have h₁ := h.plan.start.base
    have h₂ := h.plan.start.large
    omega
  have v := (enlarged u hj h.plan.start.exponent hj').mono hz le_rfl
  refine ⟨v.uses.mono (Set.compl_subset_compl.mpr
    ((h.plan.before h.interior P hi).trans (Finset.coe_subset.mpr Relay.Layout.nested))),?_⟩
  exact hq (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hD; omega))
    (paired h hi P hD v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
