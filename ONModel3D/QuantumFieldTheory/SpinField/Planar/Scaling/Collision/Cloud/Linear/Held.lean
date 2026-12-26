module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Every leg drawn from a window in the region stays in the region.
A vertical insertion uses its one chosen site on both copies. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose Legs)

def InSet (A : Set Site) (P : List Dose) : Prop := ∀ w ∈ P, (w.support : Set Site) ⊆ A

variable {A B : Set Site} {P N Q R : List Dose} {v w : Dose} {V : Vector} {i : Site}

theorem InSet.nil : InSet A [] := by simp [InSet]

theorem InSet.mono (h : InSet A P) (hab : A ⊆ B) : InSet B P :=
  fun u hu => (h u hu).trans hab

theorem InSet.cons (hw : (w.support : Set Site) ⊆ A) (h : InSet A P) : InSet A (w :: P) :=
  List.forall_mem_cons.mpr ⟨hw, h⟩

theorem InSet.singleton (hw : (w.support : Set Site) ⊆ A) : InSet A [w] :=
  InSet.cons hw InSet.nil

theorem InSet.append (h : InSet A P) (g : InSet A N) : InSet A (P ++ N) :=
  List.forall_mem_append.mpr ⟨h, g⟩

theorem InSet.replicate (hv : (v.support : Set Site) ⊆ A) (a : ℕ) :
    InSet A (List.replicate a v) := by
  intro u hu
  rw [(List.mem_replicate.mp hu).2]
  exact hv

theorem InSet.picks (h : InSet A P) {p : List Site} (hp : Picks P p) : ∀ i ∈ p, i ∈ A := by
  intro i hi
  obtain ⟨u, hu, hi⟩ := hp.mem hi
  exact h u hu hi

theorem InSet.draw_legs (h : InSet A P) {p : List Site} (hp : p ∈ (draw P).support)
    (c : Bool) : ∀ x ∈ legs c p, x.2 ∈ A := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact h.picks (mem_draw hp) j hj

theorem held_act {I : Type} {u : I →₀ ℝ} {φ : I → Vector}
    (h : ∀ j ∈ u.support, held A (φ j)) : held A (act φ u) := by
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_act hx
  exact h j hj x hx

theorem held_basis {U W : Legs} (h : Ring.inside A U W) : held A (basis U W) := by
  intro x hx
  obtain rfl := mem_pure.mp hx
  exact h

theorem held_tensor (hP : InSet A P) (hN : InSet A N) (hQ : InSet A Q) (hR : InSet A R) :
    held A (tensor P N Q R) := by
  unfold tensor
  refine held_act fun p hp => held_act fun n hn => held_act fun q hq => held_act fun r hr => ?_
  exact held_basis ⟨List.forall_mem_append.mpr ⟨hP.draw_legs hp true, hQ.draw_legs hq false⟩,
    List.forall_mem_append.mpr ⟨hN.draw_legs hn true, hR.draw_legs hr false⟩⟩

theorem held_power (hv : (v.support : Set Site) ⊆ A) (a b : ℕ) : held A (power v a b) :=
  held_tensor (InSet.replicate hv a) InSet.nil (InSet.replicate hv b) InSet.nil

theorem held.insertAt (h : held A V) (hi : i ∈ A) (c : Bool) :
    held A (Cloud.insertAt i c V) := by
  unfold Cloud.insertAt
  refine held_act fun u hu => ?_
  change held A (basis ((c,i)::u.1) ((!c,i)::u.2))
  exact held_basis ⟨List.forall_mem_cons.mpr ⟨hi, (h u hu).1⟩,
    List.forall_mem_cons.mpr ⟨hi, (h u hu).2⟩⟩

theorem held.raise (h : held A V) (hw : (w.support : Set Site) ⊆ A) :
    held A (Cloud.raise w V) := by
  unfold Cloud.raise
  exact held_act fun j hj => (h.insertAt (hw hj) true).add (h.insertAt (hw hj) false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
