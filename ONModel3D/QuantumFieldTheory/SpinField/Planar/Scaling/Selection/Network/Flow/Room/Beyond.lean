module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On an exterior shell every leg is closer to the common center than the shell is. The farthest retained mark controls the scale of the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

structure Beyond (F : Frame κ) (N : Tuning κ) (s : Sphere) (y : Point 2) : Prop where
  lower : F.period^N.hollow * s.2.val ≤ radius (y-s.1)
  upper : radius (y-s.1) < F.period^N.hollow * F.ratio.val * s.2.val

theorem beyond_zero {Q : Type} {g : Q → Sphere} {p : Q}
    (hy : ((p,n),y) ∈ F.beyond N g 0) : Beyond F N (top F.ratio (g p) n) y := by
  obtain ⟨h₁,h₂⟩ := hy
  change (g p).2.val * F.period^N.hollow * F.ratio.val^n ≤ radius (y-(g p).1) at h₁
  change radius (y-(g p).1) < (g p).2.val * F.period^N.hollow * F.ratio.val^(n+1) at h₂
  constructor
  · rw [top_val]
    exact (le_of_eq (by ring)).trans h₁
  rw [top_val]
  exact h₂.trans_eq (by ring)

theorem beyond_one (hy : ((q,n),y) ∈ F.beyond N id 1) :
    Beyond F N (top F.ratio (resize F.ratio q) n) y := by
  obtain ⟨h₁,h₂⟩ := hy
  change q.2.val * F.period^N.hollow * F.ratio.val^(n+1) ≤ radius (y-q.1) at h₁
  change radius (y-q.1) < q.2.val * F.period^N.hollow * F.ratio.val^(n+1+1) at h₂
  have he : (top F.ratio (resize F.ratio q) n).2.val =
      F.ratio.val*q.2.val*F.ratio.val^n := top_val _ _ _
  constructor
  · rw [he]
    exact (le_of_eq (by ring)).trans h₁
  rw [he]
  exact h₂.trans_eq (by ring)

theorem top_breadth (F : Frame κ) (q s : Sphere) (n : ℕ) (hs : s.2.val ≤ F.ratio.val*q.2.val)
    (hw : Below F.ratio.val (ring s n) w) :
    (top F.ratio s n).2.val ≤ F.ratio.val * breadth F.ratio.val (pad w q).2 := by
  rw [top_val]
  cases n with
  | zero =>
    rw [pow_zero,mul_one]
    exact hs.trans (mul_le_mul_of_nonneg_left (tip_size _ _ _) F.ratio.property.le)
  | succ n =>
    have hn := hw.trans (old_pad w q F.ratio.val)
    have ht : s.2.val * F.ratio.val^n ≤ breadth F.ratio.val (ring s (n+1)).2 :=
      last_le_breadth F.ratio.val (ring s (n+1)).2 ⟨0,Nat.one_pos⟩
    rw [pow_succ,← mul_assoc,mul_comm _ F.ratio.val]
    exact mul_le_mul_of_nonneg_left (ht.trans hn.diameter) F.ratio.property.le

theorem far_extent (F : Frame κ) (N : Tuning κ) :
    2 * F.period^N.hollow * F.ratio.val ≤ extent F N := by
  have hm := pow_pos F.period_pos N.hollow
  refine le_trans ?_ (extent_far F N)
  have hb : 0 < F.ratio.val := F.ratio.property
  rw [sq,← mul_assoc (4 * F.period^N.hollow)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hm.le) hb.le).trans
      (le_mul_of_one_le_right (by positivity) F.ratio_ge)

namespace Beyond

variable (h : Beyond F N s y) (hm : Margins F N) (hf : Fit F)
    (hl : ∀ i, LocalAt F.protect F.ratio.val s (w.2 i))
include h hm hf hl

theorem far (i : Fin w.1) : s.2.val ≤ radius (y-(w.2 i).center) := by
  linarith only [mul_le_mul_of_nonneg_right (hm.hollow_two hf) s.2.property.le,
    (hl i).center (of_fit hf),h.lower,triangle y (w.2 i).center s.1]

theorem avoids : Avoids F N w y :=
  fun i _ => ((hl i).first (of_fit hf)).le.trans ((h.far hm hf hl i).trans
    (le_mul_of_one_le_left (radial_pos _ _) (hm.hollow_one hf)))

theorem bound (hw : w.1 ≠ 0) : s.2.val ≤ extent F N * clearance w y :=
  (clearance_ge hw (fun i => le_max_of_le_left (h.far hm hf hl i))).trans
    (le_mul_of_one_le_left (clearance_pos hw y).le (extent_one _ _))

theorem small (hw : w.1 ≠ 0)
    (hd : s.2.val ≤ F.ratio.val * breadth F.ratio.val (pad w q).2) :
    clearance w y ≤ extent F N * breadth F.ratio.val (pad w q).2 := by
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  have hp := pow_pos F.period_pos N.hollow
  have hb : 0 < F.ratio.val := F.ratio.property
  have ht := le_mul_of_one_le_left s.2.property.le
    (one_le_mul_of_one_le_of_one_le (hm.hollow_one hf) F.ratio_ge)
  refine (clearance_le y i).trans (le_trans (b := 2 * F.period^N.hollow * F.ratio.val * s.2.val)
    (max_le ?_ ?_) ?_)
  · linarith only [triangle y s.1 (w.2 i).center,radius_flip s.1 (w.2 i).center,
      (hl i).center (of_fit hf),h.upper,ht]
  · have hs : 0 < s.2.val := s.2.property
    linarith only [(hl i).first (of_fit hf),ht,hs]
  have hh := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2 * F.period^N.hollow * F.ratio.val by positivity)
  refine hh.trans ?_
  rw [← mul_assoc, mul_assoc (2*F.period^N.hollow),← sq]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hp.le) (sq_nonneg _)).trans (extent_far F N))
    (breadth_nonneg _ _)

end Beyond

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
