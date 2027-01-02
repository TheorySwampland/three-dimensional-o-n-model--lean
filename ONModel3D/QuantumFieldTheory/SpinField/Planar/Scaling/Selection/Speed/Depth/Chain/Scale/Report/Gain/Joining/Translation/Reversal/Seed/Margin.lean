module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! A common starting price can be spent down to two different terminal widths. At every intermediate step the more expensive trajectory has the wider remaining price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel width_lower width_upper width_zero)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ b : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X) (ha : η.val < b.val) (hb : b.val < θ.val)
local notation "E" => D.tighten ha hb

theorem level_margin (n k : ℕ) : (D.level n k).val ≤ ((E).level n k).val :=
  max_le_max ha.le (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_left ha.le θ.val) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) _)

theorem margin_pass (hk : k < n) (x : N W) :
    D.lower (D.level_margin ha hb n (k+1)) (((E).operation n).relax k x) =
      (D.operation n).relax k (D.lower (D.level_margin ha hb n k) x) := by
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.level_margin ha hb n (k+1))
    (((E).operation n).relax k y)) f
  let J := fun y => N.eval W ((D.operation n).relax k
    (D.lower (D.level_margin ha hb n k) y)) f
  have hL : Tested L := by
    simp only [L,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun ((E).tested_point (a := (E).level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [(E).relax_atom hk]
  change N.eval _ (D.lower _ (D.atom _ w)) _ =
    N.eval _ ((D.operation n).relax k (D.lower _ (D.atom _ w))) _
  rw [D.lower_atom,D.lower_atom,D.relax_atom hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
