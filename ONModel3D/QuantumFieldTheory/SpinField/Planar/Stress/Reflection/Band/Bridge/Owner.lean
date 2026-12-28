module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Geometry

/-! Contract the observed end components without identifying the two ends with each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {i : Fin 2}
  {ρ : BondState (A r)} {x y : ↥(A r)}

def classes (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) :
    Set ↥(A r) := {y | connected (record r.s r.L ρ) i x.val y.val}

theorem classes_nonempty (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) :
    (classes ρ i x).Nonempty := ⟨x, refl _ _ _⟩

private theorem choose_eq {V : Type} {s t : Set V}
    (hs : s.Nonempty) (ht : t.Nonempty) (he : s = t) : hs.choose = ht.choose := by
  subst t
  rfl

def owner (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) : ↥(A r) :=
  (classes_nonempty ρ i x).choose

theorem owner_link (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) :
    connected (record r.s r.L ρ) i x.val (owner ρ i x).val :=
  (classes_nonempty ρ i x).choose_spec

theorem owner_eq (h : connected (record r.s r.L ρ) i x.val y.val) :
    owner ρ i x = owner ρ i y := by
  have he : classes ρ i x = classes ρ i y := by
    ext z
    exact ⟨fun h' => trans (symm h) h', fun h' => trans h h'⟩
  unfold owner
  exact choose_eq _ _ he

theorem owner_idem (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) :
    owner ρ i (owner ρ i x) = owner ρ i x :=
  owner_eq (symm (owner_link ρ i x))

theorem sides {e : ↥(internalBonds (A r))} (he : record r.s r.L ρ i e = true) :
    (e.val.1 ∈ S r ∧ target e.val ∈ S r) ∨
    (e.val.1 ∈ T r ∧ target e.val ∈ T r) :=
  retained_sides (mem_internal.mp e.property).1 (mem_internal.mp e.property).2
    ((record_true e).mp he).1

theorem first_equiv {u v : Site} (h : connected (record r.s r.L ρ) i u v) :
    u ∈ S r ↔ v ∈ S r := by
  refine preserve (P := fun w => w ∈ S r) ?_ h
  intro e he
  rcases sides he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact iff_of_true hx hy
  · exact iff_of_false (fun h' => Finset.disjoint_left.mp (disjoint r) h' hx)
      (fun h' => Finset.disjoint_left.mp (disjoint r) h' hy)

theorem last_equiv {u v : Site} (h : connected (record r.s r.L ρ) i u v) :
    u ∈ T r ↔ v ∈ T r := by
  refine preserve (P := fun w => w ∈ T r) ?_ h
  intro e he
  rcases sides he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact iff_of_false (Finset.disjoint_left.mp (disjoint r) hx)
      (Finset.disjoint_left.mp (disjoint r) hy)
  · exact iff_of_true hx hy

theorem owner_first (hx : x.val ∈ S r) : (owner ρ i x).val ∈ S r :=
  (first_equiv (owner_link ρ i x)).mp hx

theorem owner_last (hx : x.val ∈ T r) : (owner ρ i x).val ∈ T r :=
  (last_equiv (owner_link ρ i x)).mp hx

theorem owner_middle (hx : x.val ∉ S r ∪ T r) : owner ρ i x = x := by
  apply Subtype.ext
  refine (preserve (P := fun w => w = x.val) ?_ (owner_link ρ i x)).mp rfl
  intro e he
  have hn : ∀ z ∈ S r ∪ T r, z ≠ x.val := fun _ hz he' => hx (he' ▸ hz)
  exact iff_of_false
    (hn _ (Finset.mem_union.mpr ((sides he).imp And.left And.left)))
    (hn _ (Finset.mem_union.mpr ((sides he).imp And.right And.right)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
