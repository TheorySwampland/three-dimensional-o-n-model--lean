module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Breakdown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Bill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay all mark and gap costs with the preassigned fractional
loss. Each face retains half the radial logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (charge)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Real (exp log)

variable {κ : Type} {F : Frame κ} {K ε ζ R r : ℝ} {η : Wide} {c : Point 2}

set_option maxHeartbeats 1200000 in
theorem Reserve.extra (h : Reserve F K ε ζ η) (v : View F c r) (hK : 0 < K)
    (hR : r ≤ R) (g : Graph) :
    count g.word.2 * ε +
      (ε*count g.word.2+charge K (Mixed.Magnetic.slope F η)*g.gap R) +
      ε*(1+gapRate F.ratio.val*Folded.side K R (1/8) v.pose g) ≤
      ε*(1+gapRate F.ratio.val*distortion K * Folded.supplement (192*K*F.period)) +
        ζ/2*log (R/r) + ζ*Model.extent F g R := by
  have hp := h.positive
  have hd : 0 < distortion K := by unfold distortion; positivity
  have hz : 0 < ζ := (mul_pos two_pos hp).trans_le h.marks
  have hq := gapRate_pos F.ratio.val
  have hg := mul_le_mul_of_nonneg_right h.gap
    (mul_nonneg hq.le (show 0 ≤ g.gap R from Atlas.Gap.nonneg ..))
  have hm := mul_le_mul_of_nonneg_right h.marks (Nat.cast_nonneg (α := ℝ) (count g.word.2))
  have ht := mul_le_mul_of_nonneg_right h.tail
    (Real.log_nonneg ((one_le_div v.pos).mpr hR))
  have hr := mul_le_mul_of_nonneg_left (v.supplement_bound hK hR)
    (mul_nonneg (mul_nonneg hp.le hq.le) hd.le)
  unfold drag at ht
  unfold charge Mixed.Magnetic.slope Folded.side Model.extent
  unfold distortion at hg hr ht ⊢
  linarith only [hg,hm,ht,hr,hz,mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) g.word.1)]

def light (M : Model F) (ζ : ℝ) (hζ : 0 < ζ) : Model F :=
  {M with loss := ζ, loss_pos := hζ}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
