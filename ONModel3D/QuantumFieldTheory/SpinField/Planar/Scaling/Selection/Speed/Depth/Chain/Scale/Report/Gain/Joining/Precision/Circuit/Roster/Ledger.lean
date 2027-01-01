module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Record

/-! Replace a complete assignment by independent words on disjoint ranges and the exact residual word. -/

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

variable {I C : Type} [Fintype I]

structure Ledger (U : Finset Site) (b : I → Finset Site) : Prop where
  inside : ∀ i, b i ⊆ U
  separated : ∀ i j, i ≠ j → Disjoint (b i) (b j)

def rest (U : Finset Site) (b : I → Finset Site) :=
  U \ univ.biUnion b

theorem mem_rest {b : I → Finset Site} : x ∈ rest U b ↔ x ∈ U ∧ ∀ i, x ∉ b i := by
  simp [rest]

abbrev Words (C : Type) (U : Finset Site) := ↥U → C

def pull (h : X ⊆ U) (x : Words C U) : Words C X := fun i => x ⟨i.val,h i.property⟩

theorem pull_comp (h : X ⊆ U) (h' : Y ⊆ X) (x : Words C U) :
    pull h' (pull h x) = pull (h'.trans h) x := rfl

namespace Ledger

variable {b : I → Finset Site} (h : Ledger U b)

def pack (x : Words C U) : Words C (rest U b) × (∀ i, Words C (b i)) :=
  (pull sdiff_subset x,fun i => pull (h.inside i) x)

include h

theorem injective : Function.Injective (h.pack (C := C)) := by
  intro x y e
  funext i
  by_cases hb : ∃ j, i.val ∈ b j
  · obtain ⟨j,hj⟩ := hb
    exact congrFun (congrFun (congrArg Prod.snd e) j) ⟨i.val,hj⟩
  have hv := mem_rest.mpr (And.intro i.property (not_exists.mp hb))
  exact congrFun (congrArg Prod.fst e) ⟨i.val,hv⟩

theorem surjective : Function.Surjective (h.pack (C := C)) := by
  rintro ⟨x,y⟩
  let z (a : ↥U) : C :=
    if e : ∃ i, a.val ∈ b i then y e.choose ⟨_,e.choose_spec⟩
    else x ⟨_,mem_rest.mpr ⟨a.property,not_exists.mp e⟩⟩
  refine ⟨z,Prod.ext ?_ ?_⟩
  · funext a
    have he : ¬ ∃ i, a.val ∈ b i := not_exists.mpr (mem_rest.mp a.property).2
    change z ⟨a.val,_⟩ = x a
    unfold z
    rw [dite_eq_right he]
  funext i a
  have he : ∃ j, a.val ∈ b j := ⟨i,a.property⟩
  change z ⟨a.val,_⟩ = y i a
  unfold z
  rw [dite_eq_left he]
  have hi : he.choose = i := by
    by_contra hn
    exact disjoint_left.mp (h.separated _ _ hn) he.choose_spec a.property
  exact (show ∀ j (hj : a.val ∈ b j), j = i → y j ⟨a.val,hj⟩ = y i a by
    rintro _ _ rfl; rfl) _ _ hi

def equiv (h : Ledger U b) (C : Type) :
    Words C U ≃ Words C (rest U b) × (∀ i, Words C (b i)) :=
  Equiv.ofBijective h.pack ⟨h.injective,h.surjective⟩

theorem sum [DecidableEq I] [Fintype C] {G : Type*} [AddCommMonoid G]
    (f : Words C (rest U b) → (∀ i, Words C (b i)) → G) :
    (∑ z : Words C U, f (pull sdiff_subset z) (fun i => pull (h.inside i) z)) =
      ∑ x, ∑ y, f x y := by
  have he := Fintype.sum_equiv (h.equiv C)
    (fun z => f (pull sdiff_subset z) (fun i => pull (h.inside i) z))
    (fun z => f z.1 z.2) (fun _ => rfl)
  exact he.trans (Fintype.sum_prod_type _)

end Ledger

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
