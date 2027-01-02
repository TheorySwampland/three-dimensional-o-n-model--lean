module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Native
import Mathlib.Tactic.Ring

/-! Pay an arbitrary registered graph from its original slot as soon as the footprint comparison is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Seed.Cap.Occupied.History (native)
open Real (exp)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {w : Flow.Family} {Y : Graph} {s : ℝ}
    (hlen : Y.word.1 = w.1) (hcnt : Flow.count Y.word.2 = Flow.count w.2)
    (hgap : Y.gap s ≤ 32^3 * gaps w.2 2)
    (M : Model G) {η : Wide} {c : ℝ}
    (hr : G.ratio.val = F.ratio.val) (hu : 32^3*M.loss ≤ η.val)
    (hc : M.cost ≤ F.cost * exp (η.val-M.loss))
    (hm : |c| * M.mark ≤ markPrice F.ratio.val * exp (η.val-M.loss))

include hlen hcnt hgap

include hr hu in
theorem registered_size_le :
    (η.val-M.loss) * ((w.1:ℝ)+Flow.count w.2) +
      M.loss * Seed.Cap.Occupied.History.size G s Y ≤
      η.val * Slot.size F w := by
  have hg := mul_le_mul_of_nonneg_left hgap
    (gapRate_pos F.ratio.val).le
  have hk := mul_le_mul_of_nonneg_left hg M.loss_pos.le
  have hl := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (gapRate_pos F.ratio.val).le (Volume.nonneg (fun j => (w.2 j).center)
      (fun j => (w.2 j).first) 2))
  rw [Seed.Cap.Occupied.History.size,hcnt,hlen,Slot.size,hr]
  change 32^3*M.loss * (gapRate F.ratio.val * gaps w.2 2) ≤
    η.val * (gapRate F.ratio.val * gaps w.2 2) at hl
  linarith only [hl,hk,η.nonneg]

include hr hu hc hm in
theorem registered_price :
    |c|^Flow.count Y.word.2 * native M s Y ≤
      Slot.price F η.val w := by
  let d := η.val-M.loss
  have hh := registered_size_le hlen hcnt hgap M hr hu
  rw [native,hcnt,hlen,Slot.price]
  let t := w.1
  let k := Flow.count w.2
  let A := markPrice F.ratio.val
  let e := M.loss * Seed.Cap.Occupied.History.size G s Y
  change |c| ^ k * (M.cost^t * M.mark^k * exp e) ≤ F.cost^t * A^k * _
  calc
    _ = M.cost^t * (|c| * M.mark)^k * exp e := by rw [mul_pow]; ring
    _ ≤ (F.cost * exp d)^t * (A * exp d)^k * exp e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ M.cost_pos.le hc _)
          (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) M.mark_pos.le) hm _)
          (pow_nonneg (mul_nonneg (abs_nonneg _) M.mark_pos.le) _)
          (pow_nonneg (mul_pos F.cost_pos (Real.exp_pos _)).le _)) (Real.exp_pos _).le
    _ = F.cost^t * A^k * exp (d*((t:ℝ)+k)+e) := by
      rw [mul_pow,mul_pow,Real.exp_add,mul_add,Real.exp_add,mul_comm d,mul_comm d,
        Real.exp_natCast_mul,Real.exp_natCast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
      (mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg (markPrice_pos F.ratio.property).le _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
