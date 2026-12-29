module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Base

/-! # Separation of the two reflected parts of a transverse section -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Pose

open UniqueCFT.Entropy Angular

variable {b d : ℕ+}

theorem reduce_apply (q : Pose) (b d : ℕ+) (z : Sweep.Site) :
    q.reduce b d z = ((q.atSite z 0 : ZMod b.val), (q.atSite z 1 : ZMod d.val)) := by
  unfold reduce sectionAt
  rw [add_zero]

theorem reduce_mirrorX (q : Pose) (b d : ℕ+) (z : Sweep.Site) :
    q.mirrorX.reduce b d z = (-(q.reduce b d z).1, (q.reduce b d z).2) := by
  rw [reduce_apply, reduce_apply]
  simp [atSite_mirrorX, Int.cast_neg]

theorem mirrorX_reduce_inj (q : Pose) {A : Finset Sweep.Site}
    (hq : Set.InjOn (q.reduce b d) ↑A) : Set.InjOn (q.mirrorX.reduce b d) ↑A := by
  intro z hz w hw h
  rw [reduce_mirrorX, reduce_mirrorX] at h
  apply hq hz hw
  exact Prod.ext (neg_injective (congrArg Prod.fst h)) (by simpa only using (congrArg (fun p : Flat.Section b d => p.2) h))

theorem disjoint_mirrorX_reduce {q q' : Pose} {A A' : Finset Sweep.Site}
    (h : Disjoint (A.image (q.reduce b d)) (A'.image (q'.reduce b d))) :
    Disjoint (A.image (q.mirrorX.reduce b d)) (A'.image (q'.mirrorX.reduce b d)) := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hi'
  rw [reduce_mirrorX, reduce_mirrorX] at he
  have he' : q'.reduce b d w = q.reduce b d z :=
    Prod.ext (neg_injective (congrArg Prod.fst he)) (by simpa only using (congrArg (fun p : Flat.Section b d => p.2) he))
  exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨w, hw, he'⟩)

/-- Modular reduction of the incident lattice neighborhood contains every
periodic neighbor of every reduced support site. -/
theorem periodNeighbourhood_image (q : Pose) (A : Finset Sweep.Site) :
    periodNeighbourhood (A.image (q.reduce b d)) ⊆ (edgeNeighbourhood A).image (q.reduce b d) := by
  have hstep (z : Sweep.Site) (j : Fin 2) :
      q.reduce b d (z + edgeStep (q.e j)) =
        q.reduce b d z + (if q.σ j then -sectionStep b d j else sectionStep b d j) := by
    simp only [reduce_eq, sectionAt_change_step, orientedStep, Equiv.symm_apply_apply]
  have hnear (z : Sweep.Site) (hz : z ∈ A) (j : Fin 2) :
      q.reduce b d z + sectionStep b d j ∈ (edgeNeighbourhood A).image (q.reduce b d) ∧
      q.reduce b d z - sectionStep b d j ∈ (edgeNeighbourhood A).image (q.reduce b d) := by
    have hp := hstep z j
    have hm := hstep (z-edgeStep (q.e j)) j
    rw [sub_add_cancel] at hm
    have hp' : z + edgeStep (q.e j) ∈ edgeNeighbourhood A :=
      edgeEnd_mem_neighbourhood (mem_edgeStarts.mpr (.inl hz))
    have hm' : z - edgeStep (q.e j) ∈ edgeNeighbourhood A :=
      edgeStart_mem_neighbourhood (j := q.e j) (mem_edgeStarts.mpr (.inr (by rwa [sub_add_cancel])))
    by_cases hv : q.σ j
    · rw [ite_eq_left hv] at hp hm
      refine ⟨Finset.mem_image.mpr ⟨_, hm', ?_⟩, Finset.mem_image.mpr ⟨_, hp', ?_⟩⟩
      · rw [hm, add_assoc, neg_add_cancel, add_zero]
      · rwa [sub_eq_add_neg]
    · rw [ite_eq_right hv] at hp hm
      exact ⟨Finset.mem_image.mpr ⟨_, hp', hp⟩, Finset.mem_image.mpr ⟨_, hm', eq_sub_of_add_eq hm.symm⟩⟩
  intro i hi
  rcases mem_periodNeighbourhood.mp hi with hi | ⟨j, hi | hi⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (subset_edgeNeighbourhood A hz)
  · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hi
    rw [← sub_add_cancel i (sectionStep b d j), ← he]
    exact (hnear z hz j).1
  · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hi
    rw [← add_sub_cancel_right i (sectionStep b d j), ← he]
    exact (hnear z hz j).2

private theorem val_of_int {h : ℕ} {a : ℤ} (ha : 0 ≤ a) (hb : a < (2*h:ℕ)) :
    (a : ZMod (2*h)).val = a.toNat := by
  rw [← show ((a.toNat:ℤ):ZMod (2*h)) = (a : ZMod (2*h)) by rw [Int.toNat_of_nonneg ha],
    Int.cast_natCast, ZMod.val_natCast_of_lt (show a.toNat < 2*h by omega)]

/-- The ordinary and reflected interior strips have disjoint images in the
doubled periodic section. -/
theorem disjoint_reduce_mirrorX {q q' : Pose} {A A' : Finset Sweep.Site}
    (h : ℕ) (hh : 0 < h)
    (hA : ∀ z ∈ A, 2 ≤ q.atSite z 0 ∧ q.atSite z 0 ≤ (h:ℤ)-2)
    (hA' : ∀ z ∈ A', 2 ≤ q'.atSite z 0 ∧ q'.atSite z 0 ≤ (h:ℤ)-2) :
    Disjoint (A.image (q.reduce (Transverse.height h hh) d))
      (A'.image (q'.mirrorX.reduce (Transverse.height h hh) d)) := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hi'
  rw [reduce_mirrorX, reduce_apply, reduce_apply] at he
  let x := q.atSite z 0
  let y := q'.atSite w 0
  have hx := hA z hz
  have hy := hA' w hw
  change 2 ≤ x ∧ x ≤ (h:ℤ)-2 at hx
  change 2 ≤ y ∧ y ≤ (h:ℤ)-2 at hy
  have hzmod : ((2*h:ℕ):ZMod (2*h)) = 0 := ZMod.natCast_self _
  have he' : ((((2*h:ℕ):ℤ)-y : ℤ) : ZMod (2*h)) = (x : ZMod (2*h)) := by
    rw [Int.cast_sub, Int.cast_natCast, hzmod, zero_sub]
    exact congrArg Prod.fst he
  have hv := congrArg ZMod.val he'
  rw [val_of_int (a := ((2*h:ℕ):ℤ)-y) (by omega) (by omega),
    val_of_int (a := x) (by omega) (by omega)] at hv
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Pose
end
