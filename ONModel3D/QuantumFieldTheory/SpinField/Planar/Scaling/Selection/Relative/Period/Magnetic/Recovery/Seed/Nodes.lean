module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! Track individual items through a placement. A change of the common frame does not depend on their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Initial.Place (act compose stack_mem)
open Mark.Tree (nodes)
open Finset

def frameAt (P : Layout F q u k) (i : Fin k) : Sphere := (P.center i,P.scale i)

theorem act_compose (p r : Sphere) (x : Item) :
    act p (act r x) = act (compose p r) x := by
  have hp : (p.2*r.2).val = p.2.val*r.2.val := rfl
  cases x <;>
    simp only [act,compose,Placement.shift,Item.scale,Sum.map_inl,Sum.map_inr,
      smul_add,smul_smul,hp,mul_assoc,add_assoc,add_comm (p.2.val • r.1) p.1]

theorem slot_nodes (P : Layout F q u k) (x : Fin k → Flow.Slot.Local F q) (z : Item) :
    z ∈ nodes (P.assemble x).val ↔
      ∃ i w, w ∈ nodes (x i).val ∧ act (frameAt P i) w = z := by
  change z ∈ nodes (Placement.stack (P.families x)) ↔ _
  rw [stack_mem]
  refine exists_congr fun i => ?_
  have he : nodes (P.families x i) = (nodes (x i).val).image (act (frameAt P i)) :=
    Initial.Place.nodes (frameAt P i) (x i).val
  rw [he,Finset.mem_image]

variable {r : ℕ} {m : Fin k → ℕ}

theorem node_chain (e : (Σ i, Fin (m i)) ≃ Fin r)
    (P : Layout F u v k) (Q : Layout F q v r) (τ : Sphere)
    (g : ∀ i, (Fin (m i) → Flow.Slot.Local F q) → Flow.Slot.Local F u)
    (h : ∀ i (w : Fin (m i) → Flow.Slot.Local F q) z,
      z ∈ (nodes (g i w).val).image (act τ ∘ act (frameAt P i)) ↔ ∃ j a, a ∈ nodes (w j).val ∧
        act (frameAt Q (e ⟨i,j⟩)) a = z)
    (x : Fin r → Flow.Slot.Local F q) :
    (nodes (P.assemble (fun i => g i (fun j => x (e ⟨i,j⟩)))).val).image (act τ) =
      nodes (Q.assemble x).val := by
  ext z
  rw [Finset.mem_image,slot_nodes Q]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨i,c,hc,rfl⟩ := (slot_nodes P _ _).mp hb
    obtain ⟨j,a,ha,he⟩ := (h i _ _).mp (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
    exact ⟨_,a,ha,he⟩
  rintro ⟨l,a,ha,rfl⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
  have hc := (h i (fun j => x (e ⟨i,j⟩)) _).mpr ⟨j,a,ha,rfl⟩
  obtain ⟨c,hm,he⟩ := Finset.mem_image.mp hc
  exact ⟨_,(slot_nodes P _ _).mpr ⟨i,c,hm,rfl⟩,he⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
