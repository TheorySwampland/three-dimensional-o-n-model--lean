module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Balance

/-! On the physical test the two apparent powers from averaging and charging cancel at each length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Tip

open Start.Contact (entry End Index Setup output sign)
open Transfer (Map Normal)

variable {d : ℕ} {i : End F} {f : Table.Map Flow.Family} {z : Table.Map (Index d)}

open Transfer (Reads Values)

def response (T : Tuning κ) (i : End F) (j : Fin d) (z : Table.Map (Index d))
    (V : Values) (p : Root) :=
  ∑' n : ℕ, sign i * F.ratio.val^n * z (sample j (p,n)) * V (target T i (p,n))

theorem correction_value (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i : End F) (hc : 1 ≤ c) (j : Fin d)
    (z : Table.Map (Index d)) {V : Values} (hv : Reads F u r X false p.1 f c V) :
    Slot.price F p.1.val p.2.2 * correction T i c j z f p =
      Transfer.amount c p.2.2 * response T i j z V p := by
  rw [correction_eval hs hw hm i hc,response,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hp := Slot.price_pos F p.1.val p.2.2
  have hV := hv _ (carrier hs hw hm i n)
  have he : (c⁻¹)^n * (Slot.price F p.1.val (target T i (p,n)) * f (target T i (p,n))) =
      Transfer.amount c p.2.2 * V (target T i (p,n)) :=
    (congrArg ((c⁻¹)^n * ·) hV).trans
      (Local.new_marks (one_pos.trans_le hc) V (added hs hw hm i n))
  have hr : (1/2:ℝ)^n * (2*F.ratio.val*c⁻¹)^n = F.ratio.val^n * (c⁻¹)^n := by
    rw [← mul_pow,← mul_pow]
    congr 1
    ring
  change _ * (_ * (_ * (scale i c n * Slot.price F p.1.val (target T i (p,n)) /
    Slot.price F p.1.val p.2.2 * _))) = _
  rw [scale,mul_left_comm (Slot.price F p.1.val p.2.2),mul_left_comm (Slot.price F p.1.val p.2.2),
    ← mul_assoc (Slot.price F p.1.val p.2.2),mul_div_cancel₀ _ hp.ne']
  linear_combination sign i * z (sample j (p,n)) * Slot.price F p.1.val (target T i (p,n)) *
    f (target T i (p,n)) * hr + sign i * F.ratio.val ^ n * z (sample j (p,n)) * he

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
