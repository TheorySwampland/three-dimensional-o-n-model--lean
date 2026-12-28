module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition

/-! A pin beyond a concentric cube can be moved to the wall.
The original finite volume need not contain the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open NonGaussian.Threshold (betaChi_pos)

theorem boundary_upper (D K : Finset Site) (x : ↥K) : boundary D K x ≤ 6 * betaChi := by
  have h (u : Site) : (if u ∈ D \ K then betaChi else 0) ≤ betaChi := by
    split
    · exact le_rfl
    · exact betaChi_pos.le
  calc
    _ ≤ ∑ _ : Fin 3, (betaChi + betaChi) :=
      Finset.sum_le_sum fun _ _ => add_le_add (h _) (h _)
    _ = 6 * betaChi := by simp; ring

theorem boundary_interior {n : ℕ} (hn : 1 ≤ n) (D : Finset Site) {c : Site}
    (x : ↥(cube c n)) (hx : x.val - c ∈ box (n-1)) : boundary D (cube c n) x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h := Pressure.step_mem_box_succ hx i
  rw [Nat.sub_add_cancel hn] at h
  have hp : x.val + Pi.single i 1 ∈ cube c n := by
    rw [mem_cube, show x.val + Pi.single i 1 - c = x.val - c + Pi.single i 1 by abel]
    exact h.1
  have hm : x.val - Pi.single i 1 ∈ cube c n := by
    rw [mem_cube, show x.val - Pi.single i 1 - c = x.val - c - Pi.single i 1 by abel]
    exact h.2
  simp [Finset.mem_sdiff,hp,hm]

theorem supported_disjoint {S T D : Finset Site} (t : ℝ)
    (h : ∀ x ∈ S, x ∉ T) (x : ↥D) : supported D S t x * supported D T t x = 0 := by
  by_cases hs : x.val ∈ S
  · simp [supported,h x.val hs]
  · simp [supported,hs]

theorem box_le_box {r n : ℕ} (h : r ≤ n) : box r ⊆ box n := by
  intro x hx
  rw [Critical.mem_box_norm] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr h)

theorem wall_disjoint_of_lt {s r : ℕ} (hr : s < r) (x : Site) (h : x ∈ cubeWall r) :
    x ∉ box s := fun hx => (Finset.mem_sdiff.mp h).2 (box_le_box (by omega : s ≤ r-1) hx)

/-- After pinning the exterior, each site on the wall gets at most six
bonds of field. Enlarge both fields to a common strength on the full sets. -/
theorem pinned_le_wall_of_lt {s r : ℕ} (hr : s < r) {C : ℝ}
    (h : UniformCross (box r) (box s) (cubeWall r) C)
    (c : Site) (D S : Finset Site) (hS : ∀ x ∈ S, x - c ∈ box s)
    (t : ℝ) (ht : 0 < t) :
    latticeCross (cube c r) (boundary D (cube c r)) (supported (cube c r) S t) ≤ C := by
  let e := shiftEquiv c (D := cube c r) (Ω := box r) (fun _ => mem_cube)
  let u := t + 6 * betaChi
  have hβ := betaChi_pos
  have hs : 0 < u := by unfold u; positivity
  have hb := h u hs
  rw [latticeCross_swap] at hb
  refine le_trans (latticeCross_mono_embedding e.toEmbedding
    (fun x y => (shift_adjacent x.val y.val c).mp)
    (boundary_nonneg _ _) (supported_nonneg _ _ ht.le)
    (supported_nonneg _ _ hs.le) (supported_nonneg _ _ hs.le)
    (supported_disjoint u (wall_disjoint_of_lt hr)) ?_ ?_) hb
  · intro x
    change boundary D _ x ≤ if x.val - c ∈ cubeWall r then u else 0
    split
    · exact (boundary_upper D _ x).trans (le_add_of_nonneg_left ht.le)
    · rename_i hwall
      have hx : x.val - c ∈ box (r-1) := by
        by_contra hn
        exact hwall (Finset.mem_sdiff.mpr ⟨mem_cube.mp x.property,hn⟩)
      exact (boundary_interior (by omega) D x hx).le
  · intro x
    change (if x.val ∈ S then t else 0) ≤ if x.val - c ∈ box s then u else 0
    by_cases hx : x.val ∈ S
    · rw [ite_eq_left hx, ite_eq_left (hS x.val hx)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hx]
      exact ite_nonneg hs.le le_rfl

/-- First complete any missing sites in the cube, then pin its exterior. -/
theorem uniformCross_exterior_of_lt {s r : ℕ} (hr : s < r) {C : ℝ}
    (h : UniformCross (box r) (box s) (cubeWall r) C)
    (c : Site) (Λ S T : Finset Site) (hS : ∀ x ∈ S, x - c ∈ box s)
    (hT : ∀ x ∈ T, x - c ∉ box r) : UniformCross Λ S T C := by
  let K := cube c r
  let D := Λ ∪ K
  have hD : Λ ⊆ D := Finset.subset_union_left
  have hK : K ⊆ D := Finset.subset_union_right
  have hs (x : Site) (hx : x ∈ S) : x ∈ K :=
    mem_cube.mpr (box_le_box hr.le (hS x hx))
  have hdist (x : Site) (hx : x ∈ T) : x ∉ S :=
    fun hxs => hT x hx (mem_cube.mp (hs x hxs))
  intro t ht
  rw [latticeCross_swap]
  have ha := supported_nonneg D T ht.le
  have hb := supported_nonneg D S ht.le
  refine le_trans (latticeCross_mono hD (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le)
    ha hb (supported_disjoint t hdist) (fun _ => le_rfl) (fun _ => le_rfl)) ?_
  refine le_trans (cross_le_pin hK ha hb ?_ ?_) (pinned_le_wall_of_lt hr h c D S hS t ht)
  · intro x hx
    exact ite_eq_right (fun hxt => hT x.val hxt (mem_cube.mp hx))
  · intro x hx
    exact ite_eq_right (fun hxs => hx (hs x.val hxs))

theorem wall_disjoint {r : ℕ} (hr : 1 ≤ r) (x : Site) (h : x ∈ cubeWall (4*r)) :
    x ∉ box r := wall_disjoint_of_lt (by omega) x h

theorem pinned_le_wall {r : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (h : UniformCross (box (4*r)) (box r) (cubeWall (4*r)) C)
    (c : Site) (D S : Finset Site) (hS : ∀ x ∈ S, x - c ∈ box r)
    (t : ℝ) (ht : 0 < t) :
    latticeCross (cube c (4*r)) (boundary D (cube c (4*r))) (supported (cube c (4*r)) S t) ≤ C :=
  pinned_le_wall_of_lt (by omega) h c D S hS t ht

theorem uniformCross_exterior {r : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (h : UniformCross (box (4*r)) (box r) (cubeWall (4*r)) C)
    (c : Site) (Λ S T : Finset Site) (hS : ∀ x ∈ S, x - c ∈ box r)
    (hT : ∀ x ∈ T, x - c ∉ box (4*r)) : UniformCross Λ S T C :=
  uniformCross_exterior_of_lt (by omega) h c Λ S T hS hT

theorem uniformCross_swap {D S T : Finset Site} {C : ℝ} (h : UniformCross D S T C) :
    UniformCross D T S C := by
  intro t ht
  rw [latticeCross_swap]
  exact h t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
