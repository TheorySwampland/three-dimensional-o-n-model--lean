module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Collar
import Mathlib.Tactic.Linarith

/-!
# Reading the successful table from the opposite side

Two disjoint connections from the outer wall to the first wall of the
observation produce two disjoint connections from any intermediate
wall to the outer one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner

open Construction Construction.WallGate.Angle StatisticalMechanics

variable {A : Finset Site} {ω : BondState A} {i : Fin 2} {r b s : ℕ} {x y : Site}

theorem hit (hb : b ≤ r) (hs : r < s) (hx : x ∈ cubeWall b) (hy : y ∈ cubeWall s)
    (h : connected ω i x y) : ∃ z ∈ cubeWall r, connected ω i z y := by
  have hr : 1 ≤ r := by
    by_contra hn
    have he : b = 0 := by omega
    simp [he, cubeWall] at hx
  have hh : ∃ z ∈ cubeWall r, connected (Band.record r s ω) i x z := by
    refine Band.hits_wall (U := (box r : Set Site)) (box_le_box hb (Finset.mem_sdiff.mp hx).1)
      (wall_disjoint_of_lt hs y hy)
      (fun _ hu _ hv => .inl ⟨box_le_box (by omega) hu, box_le_box (by omega) hv⟩) ?_ h
    intro u hu hn v huv
    have he : u ∈ box (r-1) :=
      of_not_not fun hm => hn (Finset.mem_sdiff.mpr ⟨hu, hm⟩)
    have hm := Critical.mem_box_norm.mp he
    rw [Nat.cast_sub hr, Nat.cast_one] at hm
    rw [SetLike.mem_coe, Critical.mem_box_norm, ← dist_zero_left]
    exact (dist_triangle _ u _).trans (by rw [dist_zero_left]; linarith)
  obtain ⟨z, hz, hc⟩ := hh
  exact ⟨z, hz, Band.trans (Band.symm (Band.record_sub hc)) h⟩

theorem reverse_crossings (hb : b ≤ r) (hs : r < s) (h : TwoCrossings s b ω i) :
    TwoCrossings r s ω i := by
  obtain ⟨x, hx, y, hy, hxy, ⟨u, hu, hx'⟩, ⟨v, hv, hy'⟩⟩ := h
  obtain ⟨z, hz, hzx⟩ := hit hb hs hu hx (Band.symm hx')
  obtain ⟨w, hw, hwy⟩ := hit hb hs hv hy (Band.symm hy')
  exact ⟨z, hz, w, hw, fun e => hxy (Band.trans (Band.symm hzx) (Band.trans e hwy)),
    ⟨x, hx, hzx⟩, y, hy, hwy⟩

theorem reverse_good (hb : b ≤ r) (hs : r < s) (h : ¬ Bad r s ω) :
    ¬ Bad s b ω := fun e => h (fun i => reverse_crossings hb hs (e i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner
end
