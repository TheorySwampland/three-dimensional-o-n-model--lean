module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Price

/-! Price lowering alone intertwines both graph spaces. In particular it works for the final exit even when no reverse steps were used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000
open Acceleration.Start (drop damp_bound measurable_damp)
open Shield.Frontier.Letter.Activation.Record.Union (tensor tensor_product)
variable {h D E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}

def pass (hab : a.val ≤ b.val) : Channel Both Both 1 where
  run w := damp F (b.val-a.val) w.2.val • N.dirac w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact ((measurable_damp F _).comp
      (measurable_subtypeVal.comp measurable_snd)).mul (Table.measurable f)
  nonneg := zero_le_one
  cost w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_bound F (sub_nonneg.mpr hab) _)).trans
      (N.norm_dirac_le w)

theorem pass_apply (hab : a.val ≤ b.val) (f : Table.Map Both) (w : Both) :
    (pass hab).testTable f w = damp F (b.val-a.val) w.2.val * f w := by
  change N.eval _ (damp F _ w.2.val • N.dirac w) f = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

theorem Legal.pass (hab : a.val ≤ b.val) {f : Table.Map Both} (hf : Legal X a f) :
    Legal X b ((Passive.pass hab).testTable f) := by
  constructor
  · intro w hw
    rw [pass_apply,hf.1 w hw,mul_zero]
  intro w z ht he
  rw [pass_apply,pass_apply,← mul_assoc,← mul_assoc (Slot.price ..),price_damp,price_damp,
    sub_sub_cancel]
  exact hf.2 w z ht he

theorem Accord.pass (hab : a.val ≤ b.val) (h₀ : Accord h b P S Q) :
    Accord h a ((Passive.pass hab).push P) (drop F v r Y hab S)
      ((Passive.pass hab).push Q) := by
  apply Accord.transition h hab _ _ (fun _ hf => hf.pass hab) _ h₀
  intro f _ x y
  simp only [Passive.pass,lower,map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,
    smul_eq_mul,dual_apply]
  rw [← mul_assoc,damp_factor h a b]
  simp only [mul_assoc]
  exact mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
