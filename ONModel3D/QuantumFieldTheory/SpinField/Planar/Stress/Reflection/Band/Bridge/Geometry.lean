module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Cut

/-! Both sides of the observed annulus shield its central bonds from the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)


variable {r : Region} {x y : Site}

def interior (r : Region) : Finset Site :=
  A r \ (S r ∪ T r)

theorem Region.high (r : Region) : 2 * r.s + 2 ≤ r.L / 2 := by
  have := r.positive
  have := r.large
  omega

theorem norm_step (e : Site × Fin 3) : dist e.1 (target e) ≤ 1 := by
  rw [target, dist_comm, dist_eq_norm, add_comm e.1, add_sub_cancel_right, Pi.norm_single]
  simp

theorem move_box {r : ℕ} (hr : 1 ≤ r) (hx : x ∈ box (r-1)) (hxy : dist x y ≤ 1) :
    y ∈ box r := by
  have he := Critical.mem_box_norm.mp hx
  rw [Nat.cast_sub hr, Nat.cast_one] at he
  rw [Critical.mem_box_norm, ← dist_zero_left]
  exact (dist_triangle _ x _).trans (by rw [dist_zero_left]; linarith)

theorem box_mono {r q : ℕ} (h : r ≤ q) : box r ⊆ box q :=
  fun _ hx => Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hx).trans
    (Nat.cast_le.mpr h))


theorem disjoint (r : Region) : Disjoint (S r) (T r) := by
  have := r.high
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2
    (box_mono (by omega : 2 * r.s ≤ r.L / 2 - 1) (Finset.mem_inter.mp hx).2)

theorem touch (hx : x ∈ A r) (hn : y ∉ A r) (hxy : dist x y ≤ 1) :
    x ∈ box r.s ∨ x ∈ cubeWall r.L := by
  have := r.high
  by_cases hy : y ∈ box (r.s - 1)
  · exact .inl (move_box r.positive hy (by rwa [dist_comm]))
  exact .inr (Finset.mem_sdiff.mpr ⟨r.bounded hx, fun he =>
    hn (r.ring (Finset.mem_sdiff.mpr ⟨move_box (by omega) he hxy, hy⟩))⟩)

theorem wall_last (hx : x ∈ cubeWall r.L) : x ∈ T r := by
  have := r.high
  have hn := (Finset.mem_sdiff.mp hx).2
  exact Finset.mem_sdiff.mpr
    ⟨r.ring (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h' =>
      hn (box_mono (by omega : r.s - 1 ≤ r.L - 1) h')⟩), fun h' =>
      hn (box_mono (by omega : r.L / 2 - 1 ≤ r.L - 1) h')⟩

theorem wall_first (hx : x ∈ cubeWall r.s) : x ∈ S r := by
  have := r.high
  have hm := (Finset.mem_sdiff.mp hx).1
  have hn := (Finset.mem_sdiff.mp hx).2
  exact Finset.mem_inter.mpr
    ⟨r.ring (Finset.mem_sdiff.mpr ⟨box_mono (by omega : r.s ≤ r.L) hm, hn⟩),
      box_mono (by omega : r.s ≤ 2*r.s) hm⟩

theorem near_first (hx : x ∈ S r) (hxy : dist x y ≤ 1) :
    y ∉ T r := by
  have := r.high
  intro hy
  apply (Finset.mem_sdiff.mp hy).2
  apply move_box (by omega) _ hxy
  exact box_mono (by omega : 2*r.s ≤ r.L/2 - 1 - 1) (Finset.mem_inter.mp hx).2

theorem retained_sides (hx : x ∈ A r) (hy : y ∈ A r)
    (he : retain r.s r.L x y) :
    (x ∈ S r ∧ y ∈ S r) ∨ (x ∈ T r ∧ y ∈ T r) :=
  he.imp (fun e => ⟨Finset.mem_inter.mpr ⟨hx,e.1⟩, Finset.mem_inter.mpr ⟨hy,e.2⟩⟩)
    (fun e => ⟨Finset.mem_sdiff.mpr ⟨hx,e.1⟩, Finset.mem_sdiff.mpr ⟨hy,e.2⟩⟩)

theorem retained_of_ends (hx : x ∈ S r ∪ T r)
    (hy : y ∈ S r ∪ T r) (hxy : dist x y ≤ 1) :
    retain r.s r.L x y := by
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact .inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩
  · exact (near_first hx hxy hy).elim
  · exact (near_first hy (by rwa [dist_comm]) hx).elim
  · exact .inr ⟨(Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩

theorem touch_last (hx : x ∈ T r)
    (hxy : dist x y ≤ 1) (he : ¬retain r.s r.L x y) : x ∈ cubeWall (r.L / 2) := by
  have := r.high
  have hn := (Finset.mem_sdiff.mp hx).2
  have hy : y ∈ box (r.L / 2 - 1) := by
    by_contra hy'
    exact he (.inr ⟨hn,hy'⟩)
  exact Finset.mem_sdiff.mpr ⟨move_box (by omega) hy (by rwa [dist_comm]), hn⟩

theorem retain_comm : retain r.s r.L x y ↔ retain r.s r.L y x :=
  or_congr and_comm and_comm


theorem touch_first (hx : x ∈ S r)
    (hxy : dist x y ≤ 1) (he : ¬retain r.s r.L x y) : x ∈ cubeWall (2 * r.s) := by
  have := r.positive
  have hm := (Finset.mem_inter.mp hx).2
  exact Finset.mem_sdiff.mpr ⟨hm, fun hn => he (.inl ⟨hm, move_box (by omega) hn hxy⟩)⟩

theorem seen_outside (hxy : dist x y ≤ 1) (he : seen r x y) : x ∉ interior r := by
  intro hi
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hi
  apply hn
  refine Finset.mem_union.mpr ?_
  by_cases h' : y ∈ A r
  · exact (retained_sides hx h' ((seen_iff hx h').mp he)).imp And.left And.left
  exact (touch hx h' hxy).imp
    (fun hm => Finset.mem_inter.mpr ⟨hx, box_mono (by omega : r.s ≤ 2 * r.s) hm⟩) wall_last

theorem seen_comm : seen r x y ↔ seen r y x :=
  or_congr retain_comm or_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
