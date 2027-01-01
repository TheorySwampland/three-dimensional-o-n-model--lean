module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Velocity

/-! Pass a joint point test to all normal diagram measures. The movement of the unused side is exactly a change of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

namespace Union

variable (D E) (T : Reading W U)

def joint (n k m : ℕ) : N (W × U) →ₗ[ℝ] ℝ where
  toFun x := N.eval _ x (T (D.level n k) (E.level n k) m)
  map_add' := fun x y => by rw [map_add]; rfl
  map_smul' := fun c x => by rw [map_smul]; rfl

def rows (hk : k < n) (i : ℕ) :
    Channel (W × U) (W × U)
      (((max n X.card:ℕ):ℝ) * Acceleration.Start.factor B (θ.val-η.val) ^ (i+1) * 1 +
        1 * (((max n Y.card:ℕ):ℝ) * Acceleration.Start.factor C (θ.val-η.val) ^ (i+1))) :=
  let L := tensor (D.channel (le_max_right n X.card) (hk.trans_le (le_max_left ..)) i) (idle E n)
  let J := tensor (idle D n) (E.channel (le_max_right n Y.card) (hk.trans_le (le_max_left ..)) i)
  { run w := L.run w + J.run w
    test f := by
      simp only [map_add,_root_.add_apply]
      exact (L.test f).add (J.test f)
    nonneg := add_nonneg L.nonneg J.nonneg
    cost w := (norm_add_le ..).trans (add_le_add (L.cost w) (J.cost w)) }

theorem rows_run (hk : k < n) (i : ℕ) (w : W × U) :
    (rows D E hk i).run w =
      rate D E n w • split D E (D.level n (k+1)) (E.level n (k+1)) i w := by
  simp only [rows,tensor,idle,channel,rate,split,map_smul,_root_.smul_apply,smul_smul,smul_add]
  unfold loss level
  rw [mul_comm (damp F ((θ.val-η.val)/(max n Y.card:ℕ)) (E.graph w.2))]

theorem rows_push (hk : k < n) (i : ℕ) (x : N (W × U)) :
    (parallel D E n).insert k i x = (rows D E hk i).push x := by
  apply N.ext
  intro f
  let L := tensor (D.channel (le_max_right n X.card) (hk.trans_le (le_max_left ..)) i) (idle E n)
  let J := tensor (idle D n) (E.channel (le_max_right n Y.card) (hk.trans_le (le_max_left ..)) i)
  simp only [parallel,dite_eq_left hk]
  change N.eval _ (L.push x + J.push x) f = _
  rw [map_add,_root_.add_apply,Channel.push_eval,Channel.push_eval,Channel.push_eval,← map_add]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  change _ = N.eval _ (L.run w + J.run w) f
  rw [map_add]
  rfl

theorem paired (h : TestedPair D E T) (n : ℕ) :
    (parallel D E n).Paired n (joint D E T n) where
  relax := by
    intro k hk m x
    change N.eval _ ((tensor (idle D n) (idle E n)).push x)
      (T (D.level n (k+1)) (E.level n (k+1)) m) = _
    rw [Channel.push_eval]
    refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
    change N.eval _ ((tensor (idle D n) (idle E n)).run w) _ = _
    simp only [tensor,idle,map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,smul_eq_mul]
    rw [← mul_assoc,mul_comm (damp F (E.loss n) (E.graph w.2))]
    exact step D E h hk m w
  insert := by
    intro k hk m x
    let a := D.level n (k+1)
    let b := E.level n (k+1)
    change (∑ i ∈ range (m+1), N.eval _ ((parallel D E n).insert k i x) (T a b (m-i))) =
      ((m+1:ℕ):ℝ) * N.eval _ x (T (D.level n k) (E.level n k) (m+1))
    simp only [rows_push D E hk,Channel.push_eval]
    rw [← map_sum,← smul_eq_mul,← map_smul]
    refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
    change Table.eval w (∑ i ∈ range (m+1), (rows D E hk i).testTable (T a b (m-i))) =
      Table.eval w (((m+1:ℕ):ℝ) • T (D.level n k) (E.level n k) (m+1))
    rw [map_sum,map_smul]
    change (∑ i ∈ range (m+1), N.eval _ ((rows D E hk i).run w) (T a b (m-i))) = _
    simp only [rows_run,map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,h.velocity a b (width_lower ..) (width_upper ..) (width_lower ..)
      (width_upper ..),mul_left_comm]
    exact congrArg (fun u : ℝ => ((m+1:ℕ):ℝ)*u) (step D E h hk _ w)

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
