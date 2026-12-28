module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Witness

/-! Keep a common mask on all small shells. The boundary part is
supported on the inner and outer cutoffs even when the marked point
is no longer the nearest one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical Cover
open Speed (spacing)
open scoped Classical

variable {a : Spacing} {m M H J n k : ℕ} {d : ℤ} {z : Site}
    {c : Channel} {v : Flow n} {x : Fin n → Site} {t s h K : ℝ}

def Active (s : ℝ) (d : ℤ) (c : Channel) : Prop :=
  ∀ i j, c = .inr (i,j) → Real.exp d ≤ 9 * s^2 ∨ 16 / s^2 ≤ Real.exp d

def gain (a : Spacing) (m : ℕ) (s : ℝ) (d : ℤ) (c : Channel) (z : Site) :=
  if Real.exp d ≤ 1 ∧ Active s d c then model a m c z / length a d c else 0

theorem gain_le (hz : z ∈ offsets a m M d) :
    |gain a m s d c z| ≤ 1 := by
  rw [gain]
  split
  · rw [abs_div,abs_of_pos (length_pos ..)]
    exact (div_le_one (length_pos ..)).mpr (model_bound hz c)
  norm_num

theorem gain_far (hk : 1 ≤ K) (hd : 10000*K ≤ Real.exp d) :
    gain a m s d c z = 0 :=
  ite_eq_right (fun h => (show 1 < Real.exp d by linarith).not_ge h.1)

theorem inactive (u : Sizes a s h m) (p : Layout m H (horizon a s) x)
    (hn : 0 < n) (hz : z ∈ offsets a m (horizon a s) (unpack k).1)
    (hc : ¬ Active s (unpack k).1 (unpack k).2) (j : Fin n) :
    mask a m (horizon a s) hn v x j k z = 0 ∧
    gain a m s (unpack k).1 (unpack k).2 z = 0 := by
  refine ⟨?_, ite_eq_right (fun h => hc h.2)⟩
  by_contra hm
  exact hc (fun _ _ he => u.tensor_radii p hn hz he hm)

theorem gain_near (u : Sizes (spacing t) s h m)
    (p : Layout m H (horizon (spacing t) s) x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) (hu : (spacing t).val * H ≤ 1)
    (hn : 0 < n) (hv : Plateau (spacing t) H x (v x))
    (hz : z ∈ offsets (spacing t) m (horizon (spacing t) s) (unpack k).1)
    (hr : reach t (unpack k).1 ≤ stepRadius H J) (j : Fin n) :
    mask (spacing t) m (horizon (spacing t) s) hn v x j k z =
    gain (spacing t) m s (unpack k).1 (unpack k).2 z := by
  obtain ⟨he,hd⟩ := p.reach_near hj hm hu hz hr
  by_cases hc : Active s (unpack k).1 (unpack k).2
  · rw [gain,ite_eq_left ⟨hd,hc⟩,p.mask_near hv hn j k he]
  obtain ⟨hs,hg⟩ := inactive (v := v) u p hn hz hc j
  exact hs.trans hg.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
