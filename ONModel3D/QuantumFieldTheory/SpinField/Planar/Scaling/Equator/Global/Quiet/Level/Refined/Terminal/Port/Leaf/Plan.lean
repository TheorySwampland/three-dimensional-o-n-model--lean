module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Leaf.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prepare both the terminal union and the terminal intersection of a small circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Metric Real
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (size offset post unit)
open scoped Pointwise

variable {θ r d s t u w h p : ℝ} {F E : Set ℂ}

theorem leaf (ht : θ ∈ belt) (hr : r ∈ widths) (hw : w ∈ tiny)
    (h₁ : w/10 ≤ d) (hd : d ∈ Ioc 0 (1/1000)) (s : ℝ) :
    Opened θ d s (w/2) r w ∧ Closed θ d s (w/2) r w := by
  let g := Bow.Fan.Data.mk ht hd hr
  let a := s-w/2
  let b := s+w/2
  have hab : a ≤ b := by unfold a b; linarith only [hw.1]
  have heq : b = a+w := by unfold a b; ring
  have ho (u : ℝ) : IsOpen (Bow.cap (θ,r) d u) := by rw [g.disk]; exact isOpen_ball
  have hf : frontier (Bow.join (θ,r) d a b) ⊆ Bow.Fan.support θ d r a b :=
    (frontier_union_subset ..).trans ((union_subset_union
      (inter_subset_left.trans (circle g a)) (inter_subset_right.trans (circle g b))).trans
        subset_union_left)
  have hi : frontier (Bow.cap (θ,r) d a ∩ Bow.cap (θ,r) d b) ⊆ Bow.Fan.support θ d r a b :=
    (frontier_inter_subset ..).trans ((union_subset_union
      (inter_subset_left.trans (circle g a)) (inter_subset_right.trans (circle g b))).trans
        subset_union_left)
  refine ⟨⟨(ho a).union (ho b),(Bow.Fan.upper_sheet ht hd a b).open_set _ hr,
    leaf_rim g hw h₁ heq hf (g.outer_rim a b),?_⟩,
    ⟨(Bow.Fan.lower_sheet ht hd hab).open_set _ hr,(ho a).inter (ho b),
      leaf_rim g hw h₁ heq (g.inner_rim a b) hi,inter_subset_left.trans (contained g a)⟩⟩
  rintro z ⟨v,_,hv⟩
  exact contained g v hv

theorem leaves (ht : θ ∈ belt) (hw : w ∈ tiny) (h₁ : w/10 ≤ d)
    (hd : d ∈ Ioc 0 (1/1000)) (hs : t = s+w) :
    Plan θ w (fun r => Bow.join (θ,r) d s t) (fun r => Bow.upper (θ,r) d s t) ∧
    Plan θ w (fun r => Bow.lower (θ,r) d s t)
      (fun r => Bow.cap (θ,r) d s ∩ Bow.cap (θ,r) d t) := by
  have hu : w/2 ∈ Icc 0 w := ⟨(half_pos hw.1).le,half_le_self hw.1.le⟩
  have hp : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd.1.le
    (by linarith only [hd.2,pi_gt_three])
  have hv := visible_pole ((abs_of_pos hd.1).trans_le (hd.2.trans (by norm_num : (1:ℝ)/1000 ≤ 1/100)))
  have he := outer ht hw hu hp hv (fun r hr => (leaf ht hr hw h₁ hd (s+w/2)).1)
  have hi := inner ht hw hu hp hv (fun r hr => (leaf ht hr hw h₁ hd (s+w/2)).2)
  rw [add_sub_cancel_right,show s+w/2+w/2 = t by linarith only [hs]] at he hi
  exact ⟨he,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
