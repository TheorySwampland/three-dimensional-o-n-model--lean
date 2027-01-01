module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Shelter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The costs of deleting the temporary boundary and restoring a marked leg apply directly to the three uncorrected terms and the magnetic correction. -/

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

theorem same_weight {P : Type} [MeasurableSpace P] (a : Weight P)
    {m : P → ℝ} {p : P} (hm : |m p| ≤ K) : Weight.Pays a a m K p := by
  rw [Weight.Pays,sub_self,max_self,Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_right hm (a.pos p).le

theorem Charge.grow (h : Charge F K c v w) (ha : 0 ≤ a) :
    |c| * (F.diagram.amp v * a) * exp (max 0 (F.diagram.size v - F.diagram.size w)) ≤
      K * (F.diagram.amp w * a) := by
  rw [← mul_assoc,mul_right_comm _ a, ← mul_assoc K]
  exact mul_le_mul_of_nonneg_right h ha

theorem Ample.drop (h : Ample F N K) (w : Family) (q : Sphere) (hc : |c| ≤ 1) :
    Charge F K c w (pad w q) :=
  charge (((pad_loss w q F.ratio.val).fixed F.ratio_ge F.cost_pos hc).mono
    F.ratio.property F.cost_pos h.bounds.drop)

theorem Ample.correction (h : Ample F N K) (w : Family) (q : Sphere) (hc : |c| ≤ expense F.ratio.val w.2) :
    |c| * F.diagram.amp w * exp (max 0 (F.diagram.size w - F.diagram.size (pad w q))) ≤
      K * (F.diagram.amp (pad w q) * expense F.ratio.val w.2) := by
  have hd := (h.drop w q (show |(1:ℝ)| ≤ 1 by norm_num)).grow (size_pos F.ratio.val w).le
  rw [abs_one,one_mul,mul_comm (F.diagram.amp w)] at hd
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (F.diagram.pos w).le) (Real.exp_pos _).le).trans hd

theorem Ample.touch_price (h : Ample F N K) (hf : Fit F) (hw : Proper F w)
    (hm : IsPoint w m) (q : Sphere) :
    Charge F K 1 (Frame.rooted (root w (slot w (Nat.pair m 0)))) (pad w q) := by
  let a : Fin w.1 := ⟨m,hm.1⟩
  have he : slot w (Nat.pair m 0) = w.2 a := slot_eq w a 0
  have ht : (w.2 a).marks = 0 := by rw [← he]; exact hm.2
  have hl := (root_loss hf hw.legal ht).trans (pad_loss w q F.ratio.val)
  rw [Nat.zero_add,zero_add (1:ℝ)] at hl
  rw [he]
  exact charge ((hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.drop)

theorem Proper.point (hw : Proper F w) (hf : Fit F) (hm : IsPoint w m) :
    let p := Flow.root w (slot w (Nat.pair m 0))
    ClearAt F p.1 p.2.1 := by
  let a : Fin w.1 := ⟨m,hm.1⟩
  have he : slot w (Nat.pair m 0) = w.2 a := slot_eq w a 0
  rw [he]
  exact hw.root hf (by rw [← he]; exact hm.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
