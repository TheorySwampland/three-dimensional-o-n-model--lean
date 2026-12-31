module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Slim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance

/-! All translated canonical increments of radius at most n touching zero are contained in the block sum of the n-window prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Tier (lo)

variable (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)

theorem initial (V : Hilbert p) (n : ℕ) :
    difference p 0 (blockSum hh n (lo hp n V)) =
      ∑ r ∈ range (n+1), difference p 0 (touch hh (canon hp V) 0 r) := by
  have hi : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  unfold lo
  rw [← canon_sum,map_sum,map_sum]
  refine sum_congr rfl fun r hr => ?_
  have h : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [blockSum_apply,map_sum,touch,packet,map_sum]
  refine (sum_coe_sort (box n) (fun u => difference p 0 (atom hh (canon hp V) r u))).trans ?_
  exact (sum_subset (Critical.Cut.box_subset (by omega : 0+r ≤ n))
    (fun u _ hu => atom_difference hh _ hi hu)).symm

set_option maxHeartbeats 500000 in
theorem local_gradient {V : Hilbert p} (h : lo hp n V = V) :
    Carrier.gradient hh (canon hp V) 0 = difference p 0 (blockSum hh n V) := by
  have he := initial hp hh V n
  rw [h] at he
  rw [he,Carrier.gradient]
  have hi : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  simp only [touch_difference hh _ hi]
  refine tsum_eq_sum fun r hr => ?_
  cases r with
  | zero => simp at hr
  | succ r =>
    have hn : n ≤ r := by simp at hr; omega
    have hl (s : ℕ) (hs : n ≤ s) : lo hp s V = V := by
      exact (congrArg (lo hp s) h.symm).trans
        (((Hilbert.sample p hp).localize_large (Critical.Cut.box_subset hs) V).trans h)
    have hu : (Hilbert.tests p).expand (box (r+1)) (canon hp V (r+1)) = 0 := by
      rw [expand_canon,Carrier.inner]
      exact sub_eq_zero.mpr ((hl (r+1) (Nat.le_succ_of_le hn)).trans (hl r hn).symm)
    simp only [atom,hu,map_zero,tsum_zero]

theorem local_sub {V W : Hilbert p} (hv : lo hp n V = V) (hw : lo hp n W = W) :
    Carrier.gradient hh (canon hp (V-W)) 0 =
      Carrier.gradient hh (canon hp V) 0 - Carrier.gradient hh (canon hp W) 0 := by
  rw [local_gradient hp hh (show lo hp n (V-W) = V-W by rw [map_sub,hv,hw]),
    local_gradient hp hh hv,local_gradient hp hh hw,map_sub,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
