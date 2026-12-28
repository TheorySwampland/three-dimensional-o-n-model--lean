module

public import UniqueCFT.Entropy.Partition.Record
import Mathlib.Tactic.Linarith

/-! Measure an external guard and then one cut of the first wing.
Both charges only involve mutual information in a recorded
ensemble. The remaining two pieces need no common upper bound
on their diameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier

open UniqueCFT.Entropy UniqueCFT.Entropy.Partition Finset


variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U G E A B Z L R : Finset ι}

theorem split (h : Law U S) (hz : Z ⊆ U) (hd : Disjoint L R) :
    info S Z (L ∪ R) B ≤ info S Z L B + info S Z R (L ∪ B) := by
  have hs := (h.submodular Z hz) L R
  rw [disjoint_iff_inter_eq_empty.mp hd,h.empty Z hz] at hs
  rw [h.info_eq hz,h.info_eq hz,h.info_eq hz,show R ∪ (L ∪ B) = L ∪ R ∪ B by ac_rfl]
  linarith only [hs]

theorem record (h : Law U S) (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B)
    (hg : G ⊆ U) (hc : Disjoint G A) (he : Disjoint G B) (hw : E ⊆ A) :
    info S ∅ A B ≤ info S (G ∪ E) (A \ E) B +
      2 * info S G E (U \ (G ∪ A)) + info S ∅ G B := by
  have hx := h.exterior (empty_subset U) (E := G) (A := A) (B := B)
    (by simpa using hg) (by grind [Finset.disjoint_left]) (by grind [Finset.disjoint_left])
  rw [empty_union] at hx
  have hy := h.cut hg (E := E) (A := A \ E) (B := B)
    (by grind [Finset.disjoint_left]) (by grind [Finset.disjoint_left])
    (by grind [Finset.disjoint_left]) (hd.mono sdiff_subset (Subset.refl _))
  rw [sdiff_union_of_subset hw,show (U \ (G ∪ E)) \ (A \ E) = U \ (G ∪ A) by ext; grind] at hy
  exact hx.trans (add_le_add hy le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier
end
