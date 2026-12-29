module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
public import UniqueCFT.Entropy.Partition.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Purity controls both local enlargement and the loss due to recording another block by its full unmeasured entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Partition

variable {T : Finset Bit → Finset Bit → ℝ} {U Z E A : Finset Bit}

theorem forget (h : Law U T) (hz : Z ⊆ U) (ha : A ⊆ U \ Z) : T Z A ≤ T ∅ A := by
  have he : Z ⊆ U \ ∅ := by simpa using hz
  have hg := h.gain_nonneg (Finset.empty_subset U) he
    (show A ⊆ U \ (∅ ∪ Z) by simpa using ha)
  simpa only [Finset.empty_union,sub_nonneg] using hg

theorem pin (h : Law U T) (hz : Z ⊆ U) (he : E ⊆ U \ Z)
    (ha : A ⊆ U \ (Z ∪ E)) : |T (Z ∪ E) A - T Z A| ≤ T ∅ E := by
  rw [abs_sub_comm,abs_of_nonneg (h.gain_nonneg hz he ha)]
  have hu := Finset.union_subset hz (he.trans Finset.sdiff_subset)
  have hp := h.pure _ hz (U \ (Z ∪ E)) E
    (by grind [Finset.disjoint_left]) (by ext i; grind)
  have hq := h.pure _ hu (U \ (Z ∪ E)) ∅ (by simp) (by simp)
  apply (h.gain_mono hz he ha (Finset.Subset.refl _)).trans
  rw [hq,h.empty _ hu,sub_zero,hp]
  exact forget h hz he

theorem local_change (h : Law U T) (hz : Z ⊆ U) (ha : A ⊆ U \ Z)
    (he : E ⊆ U \ (Z ∪ A)) : |T Z (A ∪ E) - T Z A| ≤ T ∅ E := by
  have hd : Disjoint A E := by grind [Finset.disjoint_left]
  have hu := h.submodular Z hz A E
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,h.empty Z hz,zero_add] at hu
  let R := U \ (Z ∪ (A ∪ E))
  have hr : Disjoint R E := by unfold R; grind [Finset.disjoint_left]
  have hv := h.submodular Z hz R E
  rw [Finset.disjoint_iff_inter_eq_empty.mp hr,h.empty Z hz,zero_add] at hv
  have hp := h.pure _ hz (A ∪ E) R
    (by unfold R; grind [Finset.disjoint_left]) (by ext i; unfold R; grind)
  have hq := h.pure _ hz A (R ∪ E)
    (by unfold R; grind [Finset.disjoint_left]) (by ext i; unfold R; grind)
  rw [← hp,← hq] at hv
  apply le_trans _ (forget h hz (show E ⊆ U \ Z by grind))
  rw [abs_le]
  constructor <;> linarith only [hu,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail
end
