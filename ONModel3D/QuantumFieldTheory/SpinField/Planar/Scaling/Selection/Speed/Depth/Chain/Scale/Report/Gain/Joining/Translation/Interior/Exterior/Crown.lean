module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Renew
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the real components of each crown with the same level rate as the enclosing ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Joint.Density.Annulus (crown)
open Acceleration.Start.Transfer (amount)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J ι : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [Fintype ι]
    {F G : Frame κ} {W : Flow.Family → ℝ} {Z : Flow.Family → J}
    {c C : ℝ} {η : Wide} {w : Flow.Family} {q : Flow.Sphere} {n : ℕ}

set_option maxHeartbeats 1000000

omit [Fintype κ] in
def crownCost (F G : Frame κ) (η : Wide) (i : κ) :=
  ∑ k, |F.ends.left i k| * outerFee F G η 4 F.ends.unit.val (F.ends.outer k).size

omit [Fintype κ] in
theorem crownCost_nonneg (F G : Frame κ) (η : Wide) (i : κ) : 0 ≤ crownCost F G η i :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (outerFee_pos ..).le

variable (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2) (hC : 0 ≤ C)
    (hW : ∀ x, Acceleration.Start.Transfer.amount c x * |W x| ≤ C * load G.ratio.val G.cost η.val x)

include hr hf hc hη hC hW

omit [Fintype κ] in
theorem crown_value (w : Flow.Family) (q : Flow.Sphere) (n : ℕ) (k : Fin F.ends.count) :
    Acceleration.Start.Transfer.amount c w * |W (Flow.join w (F.crown k ((w,q),n)))| ≤
      outerFee F G η 4 F.ends.unit.val (F.ends.outer k).size *
        (C * paddedPrice G η w q * layerRate F.ratio.val^n) := by
  refine (mul_le_mul_of_nonneg_right (amount_le_join hc w (F.crown k ((w,q),n))) (abs_nonneg _)).trans ?_
  refine (hW _).trans ?_
  refine (mul_le_mul_of_nonneg_left (outer_price hr hη w q n hf k) hC).trans_eq ?_
  ring

omit [Fintype κ] in
theorem crown_bound (w : Flow.Family) (q : Flow.Sphere) (n : ℕ) (i : κ) :
    Acceleration.Start.Transfer.amount c w * |crown F W (w,q) n i| ≤
      crownCost F G η i * (C * paddedPrice G η w q * layerRate F.ratio.val^n) := by
  have ht : 0 ≤ Acceleration.Start.Transfer.amount c w := (pow_pos (zero_lt_one.trans_le hc) _).le
  rw [crown]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum,crownCost,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [smul_eq_mul,abs_mul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (crown_value hr hf hc hη hC hW w q n k) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
