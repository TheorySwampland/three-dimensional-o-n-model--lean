module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Ledger

/-! A roster has one retained word, a word for each output component and one for every free parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}

variable {I L C : Type} [Fintype I] [Fintype L]
    {u₁ : I → Finset Site} {u₂ : L → Finset Site}

def ticket (X : Finset Site) (u₁ : I → Finset Site) (u₂ : L → Finset Site) :
    Option (I ⊕ L) → Finset Site
  | none => X
  | some (.inl i) => u₁ i
  | some (.inr j) => u₂ j

omit [Fintype I] [Fintype L] in
theorem combine (hx : X ⊆ U) (hu : Ledger U u₁) (hv : Ledger U u₂)
    (hx₁ : ∀ i, Disjoint X (u₁ i)) (hx₂ : ∀ j, Disjoint X (u₂ j))
    (h : ∀ i j, Disjoint (u₁ i) (u₂ j)) :
    Ledger U (ticket X u₁ u₂) := by
  constructor
  · rintro (_|(_|_))
    · exact hx
    · exact hu.inside _
    exact hv.inside _
  rintro (_|(i|j)) (_|(i'|j')) e
  · exact (e rfl).elim
  · exact hx₁ i'
  · exact hx₂ j'
  · exact (hx₁ i).symm
  · exact hu.separated i i' (fun h => e (by rw [h]))
  · exact h i j'
  · exact (hx₂ j).symm
  · exact (h i' j).symm
  · exact hv.separated j j' (fun h => e (by rw [h]))

def unroll (X : Finset Site) (u₁ : I → Finset Site) (u₂ : L → Finset Site) (C : Type) :
    (∀ i, Words C (ticket X u₁ u₂ i)) ≃
    Words C X × (∀ i, Words C (u₁ i)) × (∀ j, Words C (u₂ j)) where
  toFun x := (x none,fun i => x (some (.inl i)),fun j => x (some (.inr j)))
  invFun z
    | none => z.1
    | some (.inl i) => z.2.1 i
    | some (.inr j) => z.2.2 j
  left_inv x := by funext i; rcases i with _|(_|_) <;> rfl
  right_inv _ := rfl

theorem sum_ticket [Fintype C] {G : Type*} [AddCommMonoid G]
    (h : Ledger U (ticket X u₁ u₂))
    (f : Words C (rest U (ticket X u₁ u₂)) → Words C X →
      (∀ i, Words C (u₁ i)) → (∀ j, Words C (u₂ j)) → G) :
    (∑ z : Words C U, f (pull sdiff_subset z) (pull (h.inside none) z)
      (fun i => pull (h.inside (some (.inl i))) z)
      (fun j => pull (h.inside (some (.inr j))) z)) =
      ∑ x, ∑ y, ∑ u, ∑ v, f x y u v := by
  have he := h.sum (fun x z => f x (z none)
    (fun i => z (some (.inl i))) (fun j => z (some (.inr j))))
  refine he.trans (sum_congr rfl fun x _ => ?_)
  have hh := Fintype.sum_equiv (unroll X u₁ u₂ C)
    (fun z => f x (z none) (fun i => z (some (.inl i))) (fun j => z (some (.inr j))))
    (fun z => f x z.1 z.2.1 z.2.2) (fun _ => rfl)
  refine hh.trans ((Fintype.sum_prod_type _).trans ?_)
  exact sum_congr rfl fun y _ => Fintype.sum_prod_type _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
