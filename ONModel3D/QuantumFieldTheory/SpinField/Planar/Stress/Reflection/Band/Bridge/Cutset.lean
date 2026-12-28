module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Model

/-! The possible mergers through the exterior involve at most the counted end components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {ρ : BondState (A r)} {i : Fin 2}
    {b : Bool} {x : ↥(A r)} {z : Site}

theorem ends_first (h : z ∈ ends r.s r.L ρ i false) : z ∈ S r :=
  wall_first (active_reaches (ρ := ρ) (i := i) (r := r.s) (R := 2 * r.s) h).1

theorem ends_last (h : z ∈ ends r.s r.L ρ i true) : z ∈ T r :=
  wall_last (active_reaches (ρ := ρ) (i := i) (r := r.L) (R := r.L / 2) h).1

theorem ends_subset (h : z ∈ ends r.s r.L ρ i b) : z ∈ A r := by
  cases b
  · exact (Finset.mem_inter.mp (ends_first h)).1
  · exact (Finset.mem_sdiff.mp (ends_last h)).1

def exposed (ρ : BondState (A r)) (i : Fin 2) (b : Bool) : Finset (Node (A r)) :=
  (ends r.s r.L (record r.s r.L ρ) i b).attach.image fun x =>
    node ρ i ⟨x.val, ends_subset x.property⟩

def cutset (ρ : BondState (A r)) : Finset (Node (A r)) :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion (exposed ρ i)

theorem card_cutset (ρ : BondState (A r)) :
    (cutset ρ).card ≤ count r.s r.L (record r.s r.L ρ) := by
  unfold count cutset
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => ?_)
  unfold exposed
  exact Finset.card_image_le.trans_eq Finset.card_attach

theorem mem_cutset (hz : z ∈ ends r.s r.L (record r.s r.L ρ) i b)
    (h : connected (record r.s r.L ρ) i x.val z) : node ρ i x ∈ cutset ρ := by
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨z,hz⟩, Finset.mem_attach _ _, ?_⟩⟩⟩
  exact Prod.ext rfl (owner_eq (symm h))

theorem first_cutset (hx : x.val ∈ cubeWall (2 * r.s)) (hz : z ∈ cubeWall r.s)
    (h : connected (record r.s r.L ρ) i x.val z) : node ρ i x ∈ cutset ρ := by
  have hm := active_mem hz ⟨x.val, hx, symm h⟩
  exact mem_cutset (b := false) hm (trans h (endpoint_mem hz).2)

theorem last_cutset (hx : x.val ∈ cubeWall (r.L / 2)) (hz : z ∈ cubeWall r.L)
    (h : connected (record r.s r.L ρ) i x.val z) : node ρ i x ∈ cutset ρ := by
  have hm := active_mem hz ⟨x.val, hx, symm h⟩
  exact mem_cutset (b := true) hm (trans h (endpoint_mem hz).2)

/-- A component can be affected by the unobserved exterior only if it
reaches one of the two boundary regions of the observation window. -/
def Rim (ρ : BondState (A r)) (i : Fin 2) (x : Site) : Prop :=
  ∃ z, (z ∈ box r.s ∨ z ∈ cubeWall r.L) ∧ connected (record r.s r.L ρ) i x z

theorem rim_iff {y z : Site} (h : connected (record r.s r.L ρ) i y z) :
    Rim ρ i y ↔ Rim ρ i z := by
  constructor
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w,hw,trans (symm h) hw'⟩
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w,hw,trans h hw'⟩

private theorem first_link (hx : x.val ∈ cubeWall (2 * r.s)) (hz : z ∈ box r.s)
    (hc : connected (record r.s r.L ρ) i x.val z) :
    ∃ w ∈ cubeWall r.s, connected (record r.s r.L ρ) i x.val w := by
  have hpos := r.positive
  have hn : x.val ∉ box r.s := fun hm =>
    (Finset.mem_sdiff.mp hx).2 (box_mono (by omega : r.s ≤ 2 * r.s - 1) hm)
  have hs : ∀ u ∈ box r.s, u ∉ cubeWall r.s → ∀ v, dist u v ≤ 1 → v ∈ box r.s := by
    intro u hu hw v h
    have he : u ∈ box (r.s - 1) := by
      by_contra hn'
      exact hw (Finset.mem_sdiff.mpr ⟨hu,hn'⟩)
    exact move_box hpos he h
  have he := box_mono (by omega : r.s ≤ 2 * r.s)
  obtain ⟨w, hw, hc'⟩ := hits_wall (U := (box r.s : Set Site)) (s := r.s) (L := r.L)
    hz hn (fun _ hu _ hv => .inl ⟨he hu,he hv⟩) hs (symm (record_sub hc))
  exact ⟨w, hw, trans hc hc'⟩

theorem rim_cutset {y : Site} (hxy : dist x.val y ≤ 1)
    (he : ¬ retain r.s r.L x.val y) (hr : Rim ρ i x.val) :
    node ρ i x ∈ cutset ρ := by
  obtain ⟨z,hz,hc⟩ := hr
  rcases hz with hz | hz
  · have hz' : z ∈ A r := by
      refine (preserve (P := fun w => w ∈ A r) ?_ hc).mp x.property
      intro e _
      exact iff_of_true (mem_internal.mp e.property).1 (mem_internal.mp e.property).2
    have hs : z ∈ S r :=
      Finset.mem_inter.mpr ⟨hz', box_mono (by omega : r.s ≤ 2 * r.s) hz⟩
    have hx := touch_first ((first_equiv hc).mpr hs) hxy he
    obtain ⟨w,hw,hw'⟩ := first_link hx hz hc
    exact first_cutset hx hw hw'
  have hx := touch_last ((last_equiv hc).mpr (wall_last hz)) hxy he
  exact last_cutset hx hz hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
