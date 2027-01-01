module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Opposite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cut sphere controls the clearance and the mass of the opposite integration region, even if the nearest original item is on a much larger scale. -/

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

variable {side : Bool} {a₀ : Fin w.1}
open Motor (word capped hull opposite)

theorem window (hy : ((w,q),y) ∈ opposite F N side b) :
    radius (y-q.1) < extent F N/4 * q.2.val := by
  have ha := one_le_pow₀ (n := N.margin) F.period_gt.le
  have hb := one_le_pow₀ (n := N.hollow) F.period_gt.le
  have hm : F.period^N.margin * F.period^N.hollow ≤ extent F N / 4 :=
    by linarith only [extent_margin F N]
  cases side
  · have hu : radius (y-q.1) < q.2.val := hy.1
    exact hu.trans_le (le_mul_of_one_le_left q.2.property.le
      ((one_le_mul_of_one_le_of_one_le ha hb).trans hm))
  have hu : radius (y-q.1) < (Motor.hull F N q).2.val * F.period^N.hollow := hy.1.2
  rw [hull_size,mul_right_comm] at hu
  exact hu.trans_le (mul_le_mul_of_nonneg_right hm q.2.property.le)

theorem window_upper (hw : v.1 ≠ 0)
    (hy : radius (y-q.1) < extent F N/4 * q.2.val) :
    clearance v y ≤ extent F N*breadth F.ratio.val (pad v q).2 := by
  let i : Fin v.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  let D := breadth F.ratio.val (pad v q).2
  have ht : radius (q.1-(v.2 i).center) ≤ D := by
    have he := distance_le_breadth F.ratio.val (pad v q).2 (tip v) (Fin.castAdd 1 i)
    rw [tip_eq] at he
    simp only [pad,join,Fin.append_left] at he
    exact he
  have hd : q.2.val ≤ D := tip_size v q _
  have hu := mul_le_mul_of_nonneg_left hd (extent_pos F N).le
  have hl := mul_le_mul_of_nonneg_right (extent_two F N) (q.2.property.le.trans hd)
  refine (clearance_le y i).trans (max_le ?_ ?_)
  · linarith only [triangle y q.1 (v.2 i).center,hy,ht,hu,hl,q.2.property.le.trans hd]
  have hh := ((v.2 i).first_le F.ratio_ge).trans
    ((last_le_breadth F.ratio.val v.2 i).trans (old_pad v q F.ratio.val).diameter)
  exact hh.trans (le_mul_of_one_le_left (breadth_nonneg _ _) (extent_one _ _))

theorem Ample.opposite_region (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Pane F side w q) (b : Fin F.ends.count) :
    Region F N K (capped F side b (w,q)) (pad w q)
      {y | ((w,q),y) ∈ opposite F N side b} 1 := by
  have hv := hw.close hf hp b
  refine ⟨hv,fun y hy => h.around hf hp hv (hw.avoids h.margins hf hy),?_,?_⟩
  · intro hn y hy
    exact h.spot_cap (word_cluster hf side b q) hn (window_upper hn (window hy))
  intro hn
  refine h.ball hn (x := q.1) q.2.property (fun y hy => ?_) (fun y hy => (hw.lower hf hy).bound hn)
  exact (window hy).trans_le (mul_le_mul_of_nonneg_right
    (div_le_self (extent_pos _ _).le (by norm_num)) q.2.property.le)

theorem Pane.root (hw : Pane F side w q) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (b : Fin F.ends.count) (i : Fin (word F side b).size) :
    let p := Flow.root (capped F side b (w,q)) (Motor.tip F side b i (w,q))
    ClearAt F p.1 p.2.1 := by
  obtain ⟨j,hj⟩ := tip_index F side b i w q
  rw [← hj]
  exact (hw.close hf hp b).root hf (by rw [hj]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
