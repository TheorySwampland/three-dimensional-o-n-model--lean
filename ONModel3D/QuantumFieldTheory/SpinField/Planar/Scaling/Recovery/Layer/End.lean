module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Strip
import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell

/-!
# A single rectangular record for the common part of a strip

Only the two transverse coordinates need subdivision. In the axial
direction the entire prefix fits in one covering box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Strip

open Critical NonGaussian MeasureTheory StatisticalMechanics Finset
open Stress.Fixed.Construction.Displacement
open Report.Layer (Strip rect)
open Report.Layer.Ramp (ends rect_ends mem_rect)
open Report.White.Predict
open PhaseDiagram.Pressure (box_mem_iff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r k m N : ℕ} {B : Finset Site}
    {C : ℝ}

variable (d : Strip r)

def shifted (B : Finset Site) : Finset Site :=
  (range (r+1)).biUnion fun a => move (offset d a) B

theorem shifted_far (hb : Disjoint B (box (4*r))) :
    Disjoint (shifted d B) (box (3*r)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,rfl⟩ := (Equiv.addLeft (offset d a)).surjective x
  refine disjoint_left.mp hb ((mem_move _ _).mp hx) ?_
  rw [box_mem_iff]
  intro j
  have ht := (box_mem_iff _ _).mp (offset_mem d a) j
  have hs := (box_mem_iff _ _).mp hy j
  change -(↑(3*r) : ℤ) ≤ offset d a j + y j ∧ offset d a j + y j ≤ (↑(3*r) : ℤ) at hs
  rw [mem_range] at ha
  omega

private theorem distant (hu : d.D (k+N) ⊆ box (2*r+k-1)) (hk : 8*k ≤ r)
    {c : Site} (hc : c ∈ d.D N) :
    move c (box (2*(r/8))) ⊆ box (3*r) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (Equiv.addLeft c).surjective x
  have he := (mem_move c y).mp hx
  rw [box_mem_iff]
  intro j
  have ht := (box_mem_iff _ _).mp (hu (d.mono (show N ≤ k+N by omega) hc)) j
  have hs := (box_mem_iff _ _).mp he j
  change -(↑(3*r) : ℤ) ≤ c j + y j ∧ c j + y j ≤ (↑(3*r) : ℤ)
  omega

private theorem separated (hN : 3*r ≤ N) {p : ℕ} (hp : p ≤ r/8)
    {c : Site} (hc : c ∈ d.D p) :
    Disjoint (d.D (p+N) \ d.D N) (move c (box (2*(r/8)))) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hv,hu⟩ := mem_sdiff.mp hx
  have hh := (d.mem.mp hc).1
  have ht := LayerBridge.Patch.mem_cell.mp
    (show x ∈ LayerBridge.Patch.cell (2*(r/8)) c from hy) d.axis
  refine hu (d.mem.mpr ⟨?_, (d.mem.mp hv).2⟩)
  cases he : d.positive <;> simp only [Report.Layer.Strip.height, he, ite_true,
    Bool.false_eq_true, ite_false] at hh ⊢ <;> omega

private theorem narrow {p : ℕ} (hp : p ≤ r/8) :
    Budget.Narrow (r/8) (univ.erase d.axis) (ends d p) := by
  intro x hx i
  have hh := mem_rect.mp hx i
  by_cases hi : i = d.axis
  · subst i
    cases hs : d.positive <;> simp only [ends, hs, ite_true, Bool.false_eq_true, ite_false,
      notMem_erase, one_mul] at hh ⊢ <;> omega
  · have hw := (d.size i hi).2
    simp only [ends, ite_false, mem_erase, hi, ne_eq, not_false_eq_true,
      mem_univ, and_self, ite_true] at hh ⊢
    omega

private theorem tail_rectangle {p : ℕ} (hp : p ≤ N) :
    ∃ e : Site × Site, rect e = d.D N \ d.D p := by
  let e := {d with outer := d.outer - p}
  refine ⟨ends e (N-p), ?_⟩
  rw [rect_ends]
  suffices e.D (N-p) = d.D (p+(N-p)) \ d.D p by rwa [Nat.add_sub_of_le hp] at this
  ext x
  rw [e.mem, d.band]
  simp only [e, Report.Layer.Strip.height]

theorem face (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < C)
    (h : Budget.Bound ν (r/8) 3 C)
    (hN : 3*r ≤ N) (hk : 8*k ≤ r) (hm : m*k ≤ r/8)
    (hu : d.D (k+N) ⊆ box (2*r+k-1)) (hb : Disjoint B (box (4*r))) :
    (m : ℝ) * Report.Layer.cmi ν (d.D (k+N) \ d.D k) (d.D k) B ≤ 49^2 * C := by
  let p := m*k
  let F := shifted d B ∪ (d.D (p+N) \ d.D N)
  have hp : p ≤ N := by unfold p; omega
  have hfar := shifted_far d hb
  have hd : Disjoint F (d.D N) := disjoint_union_left.mpr
    ⟨hfar.mono_right ((d.mono (show N ≤ k+N by omega)).trans
      (hu.trans (Cut.box_subset (by omega)))), sdiff_disjoint⟩
  have hgap (c : Site) (hc : c ∈ d.D p) : Disjoint F (move c (box (2*(r/8)))) :=
    disjoint_union_left.mpr ⟨hfar.mono_right (distant d hu hk (d.mono hp hc)),
      separated d hN hm hc⟩
  have htrans (a : ℕ) (hea : a+k ≤ m*k) : move (offset d a) B ⊆ F :=
    (subset_biUnion_of_mem (fun i => move (offset d i) B)
      (mem_range.mpr (show a < r+1 by omega))).trans subset_union_left
  refine (telescope d hν hp (hd.mono_right (d.mono hp)).symm subset_union_right htrans).trans ?_
  obtain ⟨e, he⟩ := tail_rectangle d hp
  have hi : (univ.erase d.axis).card = 2 := by simp
  have hj : ({e} : Finset (Site × Site)).biUnion rect = d.D N \ d.D p := by simp [he]
  have hc := Budget.cost h ha F (univ.erase d.axis) {e} (by rw [hi]; simp)
    (ends d p) (narrow d hm) (by rw [rect_ends]; exact hd.mono_right (d.mono hp))
    (by rw [hj]; exact hd.mono_right sdiff_subset) (by rw [rect_ends]; exact hgap)
  rw [hj, rect_ends, hi] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Strip
end
