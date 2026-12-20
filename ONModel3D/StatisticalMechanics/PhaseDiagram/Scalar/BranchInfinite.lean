module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchExit
import Mathlib.Data.Set.Finite.Lattice

/-! Infinite components after deleting a finite set of lattice sites,
continuity/scalar-phase §4.3. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Branch
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

def InfiniteAt (G : SimpleGraph Site) (x : Site) : Prop :=
  Set.Infinite {y | G.Reachable x y}

variable {G H : SimpleGraph Site} {D : Set Site} {x y : Site}

theorem InfiniteAt.mono (h : InfiniteAt H x) (hle : H ≤ G) : InfiniteAt G x :=
  Set.Infinite.mono (fun _ hy => SimpleGraph.Reachable.mono hle hy) h

theorem InfiniteAt.of_reachable (h : InfiniteAt G x) (hr : G.Reachable x y) : InfiniteAt G y :=
  Set.Infinite.mono (fun _ hy => hr.symm.trans hy) h

/-- The last step out of the set starts an exterior path from its finite neighborhood. -/
private theorem last_exit (hstep : ∀ ⦃u v⦄, G.Adj u v → dist u v ≤ 1)
    (hx : x ∈ D) (h : G.Reachable x y) :
    y ∈ D ∨ ∃ z ∈ ⋃ u ∈ D, (move u (box 1) : Set Site), G.Reachable x z ∧ Avoid G D z y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl hx
  | @tail u v h huv ih =>
    by_cases hv : v ∈ D
    · exact .inl hv
    right
    rcases ih with hu | ⟨z, hz, hr, ha⟩
    · have hnear : v - u ∈ box 1 := by
        rw [mem_box_norm, Nat.cast_one, ← dist_eq_norm, dist_comm]
        exact hstep huv
      have hm : v ∈ move u (box 1) := by
        simpa only [add_comm u, sub_add_cancel] using (mem_move u (v-u)).mpr hnear
      refine ⟨v, Set.mem_iUnion₂_of_mem hu hm, ?_, hv, hv, .rfl⟩
      exact ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr h).trans huv.reachable
    · have he : (G.induce Dᶜ).Adj ⟨u, ha.notMem_right⟩ ⟨v, hv⟩ := huv
      exact ⟨z, hz, hr, ha.trans ⟨ha.notMem_right, hv, he.reachable⟩⟩

/-- At least one exterior component of a component meeting a finite set stays infinite. -/
theorem InfiniteAt.exists_away (h : InfiniteAt G x)
    (hstep : ∀ ⦃u v⦄, G.Adj u v → dist u v ≤ 1) (hd : D.Finite) (hx : x ∈ D) :
    ∃ z : ↥(Dᶜ), G.Reachable x z.val ∧ Set.Infinite {y | Avoid G D z.val y} := by
  let A := (⋃ u ∈ D, (move u (box 1) : Set Site)) ∩ {z | G.Reachable x z ∧ z ∉ D}
  have ha : A.Finite :=
    (hd.biUnion (fun u _ => (move u (box 1)).finite_toSet)).inter_of_left _
  by_contra hn
  have hf (z) (hz : z ∈ A) : Set.Finite {y | Avoid G D z y} := by
    by_contra h'
    exact hn ⟨⟨z, hz.2.2⟩, hz.2.1, h'⟩
  apply h
  refine (hd.union (ha.biUnion hf)).subset fun y hy => ?_
  rcases last_exit hstep hx hy with hm | ⟨z, hz, hr, he⟩
  · exact .inl hm
  · exact .inr (Set.mem_iUnion₂_of_mem (show z ∈ A from ⟨hz, hr, he.symm.notMem_right⟩) he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
