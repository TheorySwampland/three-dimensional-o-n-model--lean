module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the exterior integral of a single inner template to the constant weight by using the next larger lattice sphere. -/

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

theorem enlarge_seed (hB : 1 ≤ B) (hs : s.2.val = B * q.2.val) (hc : s.1 = q.1) :
    Cluster B 1 1 (1/B) s (seed q) := by
  have hb := zero_lt_one.trans_le hB
  have hr : 0 < q.2.val := q.2.property
  refine ⟨le_rfl,one_div_pos.mpr hb,(div_le_one hb).mpr hB,count_seed q,le_rfl,
    fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · rw [hc,one_mul]
    exact (radial_zero q.1).le.trans s.2.property.le
  · change 1 / B * s.2.val ≤ q.2.val
    rw [hs,one_div,inv_mul_cancel_left₀ hb.ne']
  rw [one_mul,hs]
  exact le_mul_of_one_le_left hr.le hB

theorem Cluster.enlarge (h : Cluster B m 4 a q v) (hB : 1 ≤ B) (hs : s.2.val = B*q.2.val)
    (hc : s.1 = q.1) : Cluster B m 4 (a/B) s v := by
  have hb := zero_lt_one.trans_le hB
  have hl : 4*q.2.val ≤ 4*s.2.val := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left q.2.property.le hB) (by norm_num)
  refine ⟨h.high,div_pos h.low hb,(div_le_self h.low.le hB).trans h.ratio,h.count,h.size,
    fun j => ?_,fun j => ?_,fun j => (h.last j).trans hl⟩
  · rw [hc]
    exact (h.center j).trans hl
  rw [hs,← mul_assoc,div_mul_cancel₀ a hb.ne']
  exact h.first j

theorem Cluster.constant_cost (h : Cluster B m 4 a q v) (hB : 1 ≤ B) :
    Bill.Loss (m+1) 0 (fee B m 4 (4/a) + 2) (bill B (pad v q)) emptyBill := by
  have hl := h.loss hB vacant
  rw [← move_pad] at hl
  have he : bill B (join vacant (pad v q)) = bill B (pad (join vacant v) q) :=
    reassociate _ _ _ (seed q)
  rw [← he] at hl
  have ht := ((erase_vacant (pad v q) B).trans hl).trans (from_vacant B q)
  simpa only [zero_add,add_zero] using ht

theorem core_loss (h : Cluster B m 4 a q v) (hB : 1 ≤ B)
    (hs : s.2.val = B*q.2.val) (hc : s.1 = q.1) (n : ℕ) :
    Bill.Loss (2+(2+(m+1))) n (coreFee B a m+n*9)
      (bill B (pad (join v (ring s n)) q)) emptyBill := by
  have hl := (h.enlarge hB hs hc).constant_cost hB
  let e : Sphere := top ⟨B,zero_lt_one.trans_le hB⟩ s n
  have ht : Line B n s e := line_out (b := ⟨B,zero_lt_one.trans_le hB⟩) hB s n
  have hm := ht.outward_pad v s rfl le_rfl ht.le
  have hv := (enlarge_seed hB hs hc).replace hB (join v (ring s n))
  have hh := hv.trans (hm.trans hl)
  rw [Nat.zero_add,Nat.add_zero,add_right_comm (2:ℝ) (n*9),← add_assoc (1+fee B 1 1 (1/(1/B))) _ _] at hh
  exact hh

theorem Ample.core_price (h : Ample F N K) (hf : Fit F) (b : Fin F.ends.count)
    (q : Sphere) (n : ℕ) : UnitCharge F K (F.puff n) (pad (F.core' b (q,n)) q) := by
  have hc := (fits_inner hf b).cluster hf (inner_size F b) q
  have hl := core_loss (s := resize F.ratio q) hc F.ratio_ge rfl rfl n
  exact unit_charge ((hl.external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos h.bounds.core)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
