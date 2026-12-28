module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
import Mathlib.Tactic.Linarith

/-! # Windows for the local update of one edge strip

An inner crossing touches two successive lattice shells. Around the
outer patch we keep a translated box of radius `g / 4` and its exterior
neighbor layer. Both remain separated from the two inner shells.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open LayerBridge.Patch (cell neighborhood_cell_subset)

private theorem cell_iff {n : ℕ} {z x : Site} : x ∈ cell n z ↔ ‖x - z‖ ≤ (n : ℝ) := by
  have h := mem_move (Λ := box n) z (x-z)
  rw [add_comm, sub_add_cancel, mem_box_norm] at h
  exact h

/-- Integrality is needed when the inner free radius equals exactly
three halves of the test radius. -/
private theorem beyond {n : ℕ} {x : Site} (hx : x ∉ box n) : (n : ℝ) + 1 ≤ ‖x‖ := by
  obtain ⟨a, ha⟩ := Stiffness.Twist.norm_eq_natCast x
  rw [mem_box_norm, ha] at hx
  have hh : n < a := by exact_mod_cast not_le.mp hx
  rw [ha]
  exact_mod_cast (show n + 1 ≤ a from hh)

private theorem lower_ends {n : ℕ} {e : LatticeBond}
    (h : e.1 ∉ box n ∨ target e ∉ box n) :
    (n : ℝ) ≤ ‖e.1‖ ∧ (n : ℝ) ≤ ‖target e‖ := by
  have hd : ‖target e - e.1‖ = 1 := by
    rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
  have hd' := (norm_sub_rev e.1 (target e)).trans hd
  rcases h with h | h
  · have hh := beyond h
    constructor <;> linarith only [hh, hd', norm_sub_norm_le e.1 (target e)]
  · have hh := beyond h
    constructor <;> linarith only [hh, hd, norm_sub_norm_le (target e) e.1]

private def shells (n : ℕ) : Finset Site :=
  (box (n+1)).filter fun x => (n : ℝ) ≤ ‖x‖

private theorem shell_ends {n : ℕ} {e : LatticeBond}
    (he : e ∈ Critical.Cut.crossing (box n)) :
    e.1 ∈ shells n ∧ target e ∈ shells n := by
  obtain ⟨ha, hb⟩ := Critical.Cut.crossing_ends he
  obtain ⟨hx, hy⟩ := lower_ends (n := n) (e := e)
    ((Critical.Cut.mem_crossing.mp he).elim (fun h => .inr h.2) (fun h => .inl h.1))
  exact ⟨Finset.mem_filter.mpr ⟨ha, hx⟩, Finset.mem_filter.mpr ⟨hb, hy⟩⟩

/-- A patch at scale `g/128` admits all the support and separation data
for comparison with a free box four gaps farther inward. -/
theorem window {r k g m : ℕ} {D K : Finset LatticeBond}
    (hk : r ≤ 2*k) (_hkr : k ≤ r) (hg : 8*g ≤ r) (hlarge : 128 ≤ g)
    (hD : D ⊆ Stiffness.Frozen.crossing (box (4*k)))
    (hK : K ⊆ Stiffness.Frozen.crossing (box (4*k)))
    (hp : Patch k g m K) : Nonempty (Window r k g m D K) := by
  obtain ⟨z, U, Z, hz, hpatch, hnear, hcount, hcover⟩ := hp
  let R := 4 * (k - g)
  let w := g / 4
  let I := cell w z
  let S := neighborhood I \ I
  have hR : 3*r ≤ 2*R := by unfold R; omega
  have hR' : 3*(r : ℝ) ≤ 2*R := by exact_mod_cast hR
  have hgap : (R : ℝ) + 4*g = 4*k := by
    exact_mod_cast (show R + 4*g = 4*k by unfold R; omega)
  have hw : (g : ℝ) ≤ 8*w := by
    exact_mod_cast (show g ≤ 8*w by unfold w; omega)
  have hw' : (w : ℝ) + 1 ≤ g := by
    exact_mod_cast (show w + 1 ≤ g by unfold w; omega)
  have hg' : (128 : ℝ) ≤ g := by exact_mod_cast hlarge
  have hsize (x : Site) (hx : x ∈ S) : ‖x-z‖ ≤ (g : ℝ) := by
    have h := cell_iff.mp (neighborhood_cell_subset w z (Finset.mem_sdiff.mp hx).1)
    rw [Nat.cast_add, Nat.cast_one] at h
    exact h.trans hw'
  have hsub : U ⊆ I := by
    intro x hx
    apply cell_iff.mpr
    linarith only [hnear x hx, hw, norm_nonneg (x-z)]
  have hlower (x : Site) (hx : x ∈ I ∪ S) : (R : ℝ) + 1 + g ≤ ‖x‖ := by
    have hdist : ‖x-z‖ ≤ (g : ℝ) := by
      rcases Finset.mem_union.mp hx with h | h
      · exact (cell_iff.mp h).trans (by linarith only [hw'])
      · exact hsize x h
    linarith only [hgap, hg', hz, hdist, norm_sub_rev x z, norm_sub_norm_le z x]
  have hfar (x : Site) (hx : x ∈ I ∪ S) (y : Site) (hy : y ∈ shells R) :
      (g : ℝ) ≤ ‖x-y‖ := by
    have hu := mem_box_norm.mp (Finset.mem_filter.mp hy).1
    rw [Nat.cast_add, Nat.cast_one] at hu
    linarith only [hlower x hx, hu, norm_sub_norm_le x y]
  refine ⟨⟨I, S, shells R, U, Z, z, rfl, Critical.Cut.box_subset (by omega), ?_,
    (fun _ he => shell_ends he), hpatch, hsub, ?_, ?_, hsize, ?_, ?_, ?_, hcount, hcover⟩⟩
  · intro e he
    have h := Finset.union_subset hD hK he
    obtain ⟨hx, hy⟩ := lower_ends (n := 4*k) (e := e) (Finset.mem_filter.mp h).2
    push_cast at hx hy
    change e.1 ∉ box R ∧ target e ∉ box R
    rw [mem_box_norm, mem_box_norm]
    constructor <;> linarith only [hg', hgap, hx, hy]
  · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have hu : ‖x‖ ≤ (R : ℝ) := mem_box_norm.mp hx'
    linarith only [hlower x hx, hu, hg']
  · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h := hfar x (Finset.mem_union_left _ hx) x hx'
    rw [sub_self, norm_zero] at h
    linarith only [hg', h]
  · intro x hx y hy
    have hu : (R : ℝ) ≤ ‖y‖ := (Finset.mem_filter.mp hy).2
    rw [norm_sub_rev]
    linarith only [hR', mem_box_norm.mp hx, hu, norm_sub_norm_le y x]
  · exact fun x hx => hfar x (Finset.mem_union_right _ hx)
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have hu : (w : ℝ) < ‖y-z‖ :=
        lt_of_not_ge fun h => (Finset.mem_sdiff.mp hy).2 (cell_iff.mpr h)
      linarith only [hw, hnear x hx, hu, hg', norm_sub_le_norm_sub_add_norm_sub y x z,
        norm_sub_rev x y]
    · linarith only [hg', hfar x (Finset.mem_union_left _ (hsub hx)) y hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
