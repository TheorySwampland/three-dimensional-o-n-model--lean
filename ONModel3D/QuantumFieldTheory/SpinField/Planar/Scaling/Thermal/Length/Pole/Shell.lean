module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face

/-! Intersect an ambient volume with the shell at distance 40s.
Each translated face patch is contained in a complete box of radius s
whose centre is displaced by exactly 40s in the normal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open Thermal.Ring

def inside (s N : ℕ) (c : Site) := block (40*s-1) N c

def wall (s N : ℕ) (c : Site) := block (40*s) N c \ inside s N c

def advance (s : ℕ) (c : Site) (j : Face.Index 40) : Site := c + Face.center 40 s j

def patch (s N : ℕ) (c : Site) (j : Face.Index 40) :=
  wall s N c ∩ block s N (advance s c j)

variable {s N : ℕ} {c : Site}

theorem next_normal (s : ℕ) (c : Site) (j : Face.Index 40) :
    (advance s c j j.1.1 - c j.1.1).natAbs = 40*s := by
  rw [advance, Pi.add_apply, add_sub_cancel_left, Face.center_normal]

theorem next_le (s : ℕ) (c : Site) (j : Face.Index 40) :
    ‖advance s c j - c‖ ≤ 40 * (s:ℝ) := by
  simpa only [advance, add_sub_cancel_left, Nat.cast_mul, Nat.cast_ofNat] using
    Critical.mem_box_norm.mp (Face.center_mem 40 s j)

theorem patch_subset (s N : ℕ) (c : Site) (j : Face.Index 40) :
    patch s N c j ⊆ wall s N c := Finset.inter_subset_left

private theorem cover_box {K : ℕ} (hK : 32 ≤ K) (hs : 1 ≤ s) {u : Site}
    (hi : ‖u‖ ≤ ((K*s : ℕ) : ℝ)) (ho : ¬ ‖u‖ ≤ ((K*s-1 : ℕ) : ℝ)) :
    ∃ j : Face.Index K, ‖u - Face.center K s j‖ ≤ (s:ℝ) := by
  let v : ↥(box (K*s)) := ⟨u, Critical.mem_box_norm.mpr hi⟩
  have hv : v ∈ Face.outer K s := by
    apply (Face.mem_outer (K := K) (R := s) (x := v)).mpr
    intro hh
    have hh' : ‖u‖ ≤ (↑((K-1)*s-1 : ℕ) : ℝ) := Critical.mem_box_norm.mp hh
    have hn : (K-1)*s-1 ≤ K*s-1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right s (Nat.sub_le K 1)) 1
    exact ho (hh'.trans (Nat.cast_le.mpr hn))
  obtain ⟨j,hj⟩ := Face.cover (K := K) (R := s) hK hs (x := v) hv
  exact ⟨j, Face.near_radius (K := K) (R := s) (x := v) j hj⟩

theorem cover (hs : 1 ≤ s) {x : ↥(box N)} (hx : x ∈ wall s N c) :
    ∃ j : Face.Index 40, x ∈ patch s N c j := by
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨j,hj⟩ := cover_box (by decide : 32 ≤ 40) hs
    (mem_cube.mp (mem_block.mp hx₁)) (fun h => hx₂ (mem_block.mpr (mem_cube.mpr h)))
  refine ⟨j,Finset.mem_inter.mpr ⟨hx,mem_block.mpr (mem_cube.mpr ?_)⟩⟩
  rw [advance, ← sub_sub]
  exact hj

theorem block_inside (hs : 1 ≤ s) : block s N c ⊆ inside s N c := by
  intro x hx
  exact mem_block.mpr (mem_cube.mpr ((mem_cube.mp (mem_block.mp hx)).trans
    (Nat.cast_le.mpr (by omega))))

theorem inside_union (s N : ℕ) (c : Site) :
    inside s N c ∪ wall s N c = block (40*s) N c := by
  have hi : inside s N c ⊆ block (40*s) N c := by
    intro x hx
    exact mem_block.mpr (mem_cube.mpr ((mem_cube.mp (mem_block.mp hx)).trans
      (Nat.cast_le.mpr (Nat.sub_le _ _))))
  rw [wall, Finset.union_sdiff_self_eq_union, Finset.union_eq_right.mpr hi]

private theorem adjacent (hs : 1 ≤ s) {x y : ↥(box N)} (h : ‖y.val - x.val‖ ≤ 1)
    (hx : x ∈ inside s N c) : y ∈ block (40*s) N c := by
  have hi : ‖x.val - c‖ ≤ ((40*s-1 : ℕ) : ℝ) := mem_cube.mp (mem_block.mp hx)
  rw [Nat.cast_sub (by omega : 1 ≤ 40*s), Nat.cast_one] at hi
  refine mem_block.mpr (mem_cube.mpr ?_)
  have hd := dist_triangle y.val x.val c
  simp only [dist_eq_norm] at hd
  linarith

theorem barrier (hs : 1 ≤ s) {β : ℝ} (hβ : 0 ≤ β) (c : Site)
    (e : ↥(XY.Current.internalBonds (box N))) :
    let g := freeGraph hβ (box N)
    (g.left e ∈ inside s N c → g.right e ∈ inside s N c ∪ wall s N c) ∧
    (g.right e ∈ inside s N c → g.left e ∈ inside s N c ∪ wall s N c) := by
  intro g
  rw [inside_union]
  have hd : ‖(g.right e).val - (g.left e).val‖ ≤ 1 := by
    change ‖target e.val - e.val.1‖ ≤ 1
    rw [target, add_sub_cancel_left, Pi.norm_single]
    norm_num
  exact ⟨adjacent hs hd, adjacent hs ((norm_sub_rev _ _).le.trans hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
