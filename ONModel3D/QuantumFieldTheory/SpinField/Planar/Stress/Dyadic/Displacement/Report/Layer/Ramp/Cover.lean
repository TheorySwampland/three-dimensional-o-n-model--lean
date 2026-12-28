module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell

/-!
# A separated cover by small rectangles

Take one center in each occupied grid cell. Clip each covering
cube to the tested rectangle so that its revelation can be added
to a rectangular record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


namespace Ramp

open PhaseDiagram.Pressure (box_mem_iff)

variable {r s T : ℕ} {Q : Finset Site}

private def crop (e : Site × Site) (s : ℕ) (c : Site) : Site × Site :=
  (fun j => max (e.1 j) (c j - s), fun j => min (e.2 j) (c j + s))

private theorem crop_eq (e : Site × Site) (s : ℕ) (c : Site) :
    rect (crop e s c) = rect e ∩ move c (box s) := by
  ext x
  change x ∈ rect (crop e s c) ↔ x ∈ rect e ∩ LayerBridge.Patch.cell s c
  rw [mem_rect, Finset.mem_inter, mem_rect, LayerBridge.Patch.mem_cell]
  constructor
  · intro h
    constructor <;> intro i <;> have := h i <;> simp only [crop] at this <;> omega
  · rintro ⟨h, h'⟩ i
    have := h i
    have := h' i
    simp only [crop]
    omega

theorem cover {d : ℕ} (e : Site × Site)
    (hb : ∀ x ∈ rect e, x - e.1 ∈ box (d * (s+1)))
    (hq : ∀ c ∈ rect e, Disjoint Q (move c (box (2*s)))) :
    ∃ I : Finset (Site × Site), I.card ≤ (2*d+1)^3 ∧ I.biUnion rect = rect e ∧
      ∀ a ∈ I, ∃ c : Site, rect a ⊆ move c (box s) ∧ Disjoint Q (move c (box (2*s))) := by
  let ι := ↥((rect e).image (WallGate.Angle.Patch.index e.1 s))
  choose f hf hg using fun i : ι => WallGate.Angle.Patch.center i
  let I := Finset.univ.image fun i : ι => crop e s (f i)
  have hcard : I.card ≤ Fintype.card ι :=
    Finset.card_image_le.trans_eq (Finset.card_univ)
  refine ⟨I, hcard.trans (WallGate.Angle.Patch.count hb), ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [crop_eq] at hx
      exact (Finset.mem_inter.mp hx).1
    intro x hx
    obtain ⟨i, hi⟩ := WallGate.Angle.Patch.cover e.1 s x hx
    refine Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_image_of_mem (fun j : ι => crop e s (f j)) (Finset.mem_univ i), ?_⟩
    rw [crop_eq]
    refine Finset.mem_inter.mpr ⟨hx, ?_⟩
    have := (mem_move (f i) _).mpr (hg i x hi)
    rwa [add_comm, sub_add_cancel] at this
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [crop_eq]
    exact ⟨f i, Finset.inter_subset_right, hq _ (WallGate.Angle.Patch.subset i (hf i))⟩

private theorem width (d : Strip r) (x : Site) (hx : x ∈ rect (ends d (r/3))) :
    x - (ends d (r/3)).1 ∈ box (48 * (r/8+1)) := by
  rw [box_mem_iff]
  intro i
  have h := mem_rect.mp hx i
  rw [Pi.sub_apply]
  by_cases hi : i = d.axis
  · cases hp : d.positive <;> simp only [ends, hi, hp, ite_true, Bool.false_eq_true,
      ite_false] at h ⊢ <;> omega
  · have hw := (d.size i hi).2
    simp only [ends, ite_eq_right hi] at h ⊢
    omega

private theorem gap (d : Strip r) (T : ℕ) (c : Site) (hc : c ∈ d.D (r/3)) :
    Disjoint (d.D (r/3+T) \ d.D (r/3+r/3)) (move c (box (2*(r/8)))) := by
  refine Finset.disjoint_left.mpr fun x hx hz => ?_
  obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hx
  have hh := (d.mem.mp hc).1
  have hp := LayerBridge.Patch.mem_cell.mp
    (show x ∈ LayerBridge.Patch.cell (2*(r/8)) c from hz) d.axis
  refine hu (d.mem.mpr ⟨?_, (d.mem.mp hv).2⟩)
  cases he : d.positive <;> simp only [Strip.height, he, ite_true, Bool.false_eq_true,
    ite_false] at hh ⊢ <;> omega

theorem strip_cover (d : Strip r) (T : ℕ) :
    ∃ I : Finset (Site × Site), I.card ≤ (2*48+1)^3 ∧ I.biUnion rect = d.D (r/3) ∧
      ∀ a ∈ I, ∃ c : Site, rect a ⊆ move c (box (r/8)) ∧
        Disjoint (d.D (r/3+T) \ d.D (r/3+r/3)) (move c (box (2*(r/8)))) := by
  have hg (c : Site) (hc : c ∈ rect (ends d (r/3))) := gap d T c (rect_ends d _ ▸ hc)
  simpa only [rect_ends] using cover _ (width d) hg

end Ramp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
