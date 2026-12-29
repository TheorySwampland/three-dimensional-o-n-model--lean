module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Neck
import Mathlib.Tactic.Linarith

/-! A pair of cut wings coincides locally with the selected signed
disks, including the common vertical line. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {r s b : ℝ} {w : ℂ}

private theorem depth_pos (hu : |w.im| ≤ r) (ht : |w.im| ≤ r*tan (b/2)^2)
    (hy : w.im < 0) : 0 < Shoulder.abscissa r b (-w.im) := by
  rw [abs_of_neg hy] at hu ht
  have h := reach_square (neg_pos.mpr hy).le hu ht
  have hv : 0 < Shoulder.abscissa r b (-w.im) ^ 2 := h.2.symm ▸
    mul_pos (neg_pos.mpr hy) (by linarith only [hu,hy])
  exact lt_of_le_of_ne h.1 (by intro he; rw [← he] at hv; norm_num at hv)

theorem mixed_local (hr : 0 < r) (hs : 0 < s)
    (hu : |w.im| ≤ r) (ht : |w.im| ≤ r*tan (b/2)^2)
    (hv : |w.im| ≤ s) (hk : |w.im| ≤ s*tan (b/2)^2) :
    w ∈ Shoulder.joint r b s b ↔ w ∈ localSet r (-s) := by
  rw [Shoulder.joint,Shoulder.left,Shoulder.added,Set.mem_union,mem_ofPred_eq,
    mem_ofPred_eq,localSet,mem_ofPred_eq]
  by_cases hx : w.re ≤ 0
  · rw [ite_eq_left hx,convex_piece hr hu ht,abs_of_nonpos hx]
    have h : ¬(0 ≤ w.im ∧ Shoulder.abscissa s b w.im < w.re) := by
      rintro ⟨hy,h⟩
      rw [abs_of_nonneg hy] at hv hk
      exact h.not_ge (hx.trans (reach_square hy hv hk).1)
    rw [or_iff_left h]
    exact and_congr_right fun _ => by constructor <;> intro h' <;> linarith only [h']
  rw [ite_eq_right hx,concave_piece hs hv hk,abs_of_pos (not_le.mp hx)]
  refine or_congr ?_ Iff.rfl
  exact ⟨And.left,fun hy => ⟨hy,(neg_neg_of_pos (depth_pos hu ht hy)).trans
    (not_le.mp hx)⟩⟩

theorem same_local (hr : 0 < r) (hs : 0 < s)
    (hu : |w.im| ≤ r) (ht : |w.im| ≤ r*tan (b/2)^2)
    (hv : |w.im| ≤ s) (hk : |w.im| ≤ s*tan (b/2)^2) :
    w ∈ joined r b s b ↔ w ∈ localSet r s := by
  rw [joined,Shoulder.left,mem_inter_iff,mem_ofPred_eq,mem_ofPred_eq,localSet,mem_ofPred_eq]
  by_cases hx : w.re ≤ 0
  · rw [ite_eq_left hx,convex_piece hr hu ht,abs_of_nonpos hx]
    constructor
    · rintro ⟨⟨hy,hx'⟩,_⟩
      exact ⟨hy,by linarith only [hx']⟩
    rintro ⟨hy,hx'⟩
    exact ⟨⟨hy,by linarith only [hx']⟩,hx.trans_lt (depth_pos hv hk hy)⟩
  rw [ite_eq_right hx,convex_piece hs hv hk,abs_of_pos (not_le.mp hx)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(neg_neg_of_pos
    (depth_pos hu ht h.1)).trans (not_le.mp hx)⟩,h.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
