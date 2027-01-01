module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An isolated diagram and its disconnected product obey the same compensated estimates after removal of one auxiliary sphere. -/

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

theorem vacant_count : count vacant.2 = 0 := Finset.sum_of_isEmpty (ι := Fin 0) _

theorem vacant_below (B : ℝ) (q : Sphere) : Below B (pad vacant q) (seed q) :=
  Below.join (fun i => Fin.elim0 i) (Below.refl _ _)

theorem seed_breadth (B : ℝ) (q : Sphere) : breadth B (seed q).2 ≤ q.2.val :=
  breadth_le q.2.property.le (fun _ => le_rfl) fun _ _ =>
    (radial_zero q.1).le.trans q.2.property.le

theorem vacant_size (B : ℝ) (q : Sphere) : expense B (pad vacant q).2 ≤ 2 := by
  have hd := (vacant_below B q).diameter.trans (seed_breadth B q)
  have hg : gaps (pad vacant q).2 (breadth B (pad vacant q).2) ≤ 0 := by
    refine (omega_mono (fun _ => Item.first_pos _) hd).trans ((vacant_below B q).gap _ |>.trans ?_)
    have he : gaps (seed q).2 q.2.val ≤ unitVolume*log (q.2.val/q.2.val) := by
      rw [← omega_single q.1 q.2.property le_rfl]
      exact omega_dom (z := fun _ : Fin 1 => q.1) (s := fun _ : Fin 1 => q.2.val)
        (z' := fun _ : Unit => q.1) (s' := fun _ : Unit => q.2.val)
        (fun _ => ⟨(),rfl,le_rfl⟩) (fun _ => q.2.property)
        (fun _ => q.2.property) _
    simpa only [div_self q.2.property.ne',Real.log_one,mul_zero] using he
  rw [expense,Fintype.card_fin,count_pad,vacant_count,Nat.cast_zero]
  have h : ((pad vacant q).1:ℝ) = 1 := Nat.cast_one
  rw [h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (gapRate_pos B).le hg]

def emptyBill : Bill := ⟨0,0,0⟩

theorem from_vacant (B : ℝ) (q : Sphere) :
    Bill.Loss 1 0 2 (bill B (pad vacant q)) emptyBill := by
  refine ⟨le_rfl,Nat.zero_le _,Nat.zero_le _,?_⟩
  change expense B (pad vacant q).2 ≤ 0 + 2
  rw [zero_add]
  exact vacant_size B q

theorem erase_vacant (w : Family) (B : ℝ) :
    Bill.Loss 0 0 0 (bill B w) (bill B (join vacant w)) := by
  have h := Below.right B vacant w
  have hc : (join vacant w).1 = w.1 := Nat.zero_add _
  have hm : count (join vacant w).2 = count w.2 := by rw [count_join,vacant_count,zero_add]
  simpa only [Nat.cast_zero] using h.loss (k := 0) (by omega) (by omega) hm.ge hm.le

theorem vacuum (h : Bill.Loss k n (D+n*E) (bill B (join vacant w)) (bill B (pad vacant q))) :
    Bill.Loss (k+1) n (D+2+n*E) (bill B w) emptyBill := by
  have ht := ((erase_vacant w B).trans h).trans (from_vacant B q)
  simp only [zero_add,add_zero] at ht
  rw [add_right_comm D 2]
  exact ht

theorem product (h : Bill.Loss k n (D+n*E) (bill B w) emptyBill) (v : Family) (q : Sphere) :
    Bill.Loss (1+k) n (1+D+n*E) (bill B v+bill B w) (bill B (pad v q)) := by
  have ht := (pad_loss v q B).add h
  have he : bill B (pad v q) + emptyBill = bill B (pad v q) := by
    change Bill.mk _ _ (_ + (0:ℝ)) = _
    rw [add_zero]
    rfl
  rw [he,Nat.zero_add,← add_assoc] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
