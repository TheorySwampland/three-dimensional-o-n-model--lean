module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Ribbon

/-!
# Two ways of deleting boundary bonds

First leave the caps attached and remove only the sides. In the full
lattice comparison remove the caps and side walls, retaining a short
root on each arm. The second deletion in each case is localized.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)


open XY.Current (internalBonds mem_internal)
variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

/-- A transverse cut at the outer tip of each arm. -/
def cap (u w : ℕ) := unionOf (slab u (8*w) (8*w))

/-- All outgoing bonds except those incident to a cap. -/
def sides (u w : ℕ) := Delete.cut (volume u w) \ incidentBonds (cap u w)

/-- The group of outgoing bonds to be moved with the arm. -/
def group (u w v : ℕ) (i : Arm) :=
  Delete.cut (volume u w) ∩ incidentBonds (slab u (v + 2) (8*w) i)

/-- The angular tests and the normalized deletion factors for one arm
are all read inside this set. -/
def patch (n v : ℕ) (i : Arm) :=
  (box n).filter fun x => ((n / 2 + v : ℕ) : ℤ) < coord i x ∧
    ∀ k ≠ i.1, |x k| ≤ ((n / 2 + 1 : ℕ) : ℤ)

theorem side_ribbon (h : Step x y) (hw : 1 ≤ w) (hx : x ∈ volume u w)
    (hy : y ∉ volume u w) (hc : x ∉ cap u w) :
    x ∈ ribbon u w ∧ y ∈ ribbon u w := by
  obtain ⟨i, hi⟩ := exit_arm h hw hx hy
  have hn : x ∉ slab u (8*w) (8*w) i := fun h => hc (mem_unionOf.mpr ⟨i, h⟩)
  exact exit_ribbon h (peel_high (by omega) (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
    (by omega) (by omega) hy

theorem sides_supported (hw : 1 ≤ w) {z : LatticeBond} (hz : z ∈ sides u w) :
    z.1 ∈ ribbon u w ∧ target z ∈ ribbon u w := by
  obtain ⟨h, hc⟩ := Finset.mem_sdiff.mp hz
  rw [mem_incident] at hc
  rcases cut_cases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact side_ribbon (bond_step z) hw hx hy fun h => hc (Or.inl h)
  · exact (side_ribbon (bond_step z).flip hw hy hx fun h => hc (Or.inr h)).symm

variable {v n : ℕ}

theorem root_ribbon (h : Step x y) (hv : 1 ≤ v) (hw : v ≤ w) (hx : x ∈ volume u w)
    (hy : y ∉ volume u w) (hg : ∀ i, x ∉ slab u (v + 2) (8*w) i) :
    x ∈ ribbon u v ∧ y ∈ ribbon u v := by
  obtain ⟨i, hi⟩ := exit_arm h (by omega) hx hy
  have hh := hg i
  rw [mem_slab] at hi hh
  have hh' : coord i x < ((u + (v + 2) : ℕ) : ℤ) :=
    lt_of_not_ge fun h => hh ⟨h, hi.2⟩
  have hx' : x ∈ slab u 1 (v + 1) i :=
    mem_slab.mpr ⟨hi.1, by omega, hi.2.2⟩
  exact exit_ribbon h hx' (by omega) (by omega) hy

theorem remainder_supported (hv : 1 ≤ v) (hw : v ≤ w) {z : LatticeBond}
    (hz : z ∈ Delete.cut (volume u w)) (hg : z ∉ Finset.univ.biUnion (group u w v)) :
    z.1 ∈ ribbon u v ∧ target z ∈ ribbon u v := by
  have hn (i : Arm) : z ∉ incidentBonds (slab u (v+2) (8*w) i) :=
    fun h => hg (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hz, h⟩⟩)
  rcases cut_cases hz with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact root_ribbon (bond_step z) hv hw hx hy
      fun i h => hn i (mem_incident.mpr (Or.inl h))
  · exact (root_ribbon (bond_step z).flip hv hw hy hx
      fun i h => hn i (mem_incident.mpr (Or.inr h))).symm

theorem group_subset : Finset.univ.biUnion (group u w v) ⊆ Delete.cut (volume u w) := by
  intro z hz
  obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hz
  exact (Finset.mem_inter.mp h).1

theorem patch_inside (hn : n / 2 + 8*w + 1 ≤ n)
    (hx : x ∈ slab (n / 2) (v+2) (8*w) i) (h : Step x y) :
    y ∈ patch n v i := by
  have h₀ := Cut.box_subset hn (h.in_box (slab_box hx))
  obtain ⟨h₁, _, h₂⟩ := mem_slab.mp hx
  have hs := h.axis_step i
  refine Finset.mem_filter.mpr ⟨h₀, by omega, fun k hk => ?_⟩
  have ht := abs_le.mp (h₂ k hk)
  have hu := h.bound k
  rw [abs_le]
  omega

theorem Step.refl (x : Site) : Step x x :=
  ⟨fun _ => by omega, 0, fun _ _ => rfl⟩

theorem group_supported (hn : n / 2 + 8*w + 1 ≤ n) {z : LatticeBond}
    (hz : z ∈ group (n/2) w v i) : z.1 ∈ patch n v i ∧ target z ∈ patch n v i := by
  rcases mem_incident.mp (Finset.mem_inter.mp hz).2 with h | h
  · exact ⟨patch_inside hn h (Step.refl _), patch_inside hn h (bond_step z)⟩
  · exact ⟨patch_inside hn h (bond_step z).flip, patch_inside hn h (Step.refl _)⟩

theorem output_patch (hn : n / 2 + 8*w + 1 ≤ n) (hv : 1 ≤ v) (hw : v ≤ w) :
    output (n/2) w i ⊆ patch n v i := by
  intro x hx
  have hu : x ∈ slab (n / 2) (v+2) (8*w) i :=
    slab_mono (by omega) (by omega) hx
  exact patch_inside hn hu (Step.refl _)

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
