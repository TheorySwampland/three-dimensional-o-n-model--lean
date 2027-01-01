module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.ValueAt

/-! After removing the mark weights the shell sum carries the original single power of the scale ratio and the scalar point correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

variable {p : Root} {a₀ : Wide} {W V : Values} {z f : Table.Map Flow.Family}
    {d : Vector F} {A : Dual F} {L g : Table.Map ℕ}

def raw (F : Frame κ) (T : Tuning κ) (W V : Values) (d : Vector F)
    (A : Dual F) (L g : Table.Map ℕ) (p : Root) :=
  ∑' n : ℕ, F.ratio.val^n * g n * ∫ y, integrand F T W V d A L ((p,n),y)

theorem restore (F : Frame κ) (hc : 1 ≤ c) (w v : Flow.Family)
    (hv : count v.2 = count w.2 + n) (x y : ℝ) :
    (1/2)^n * (x * (F.puff n * (c⁻¹)^n * (amount c v * y))) =
      amount c w * (F.ratio.val^n * x * y) := by
  have hp := one_pos.trans_le hc
  have ht : (c⁻¹)^n * amount c v = amount c w := by
    rw [amount,amount,hv,pow_add,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_pos hp _).ne',mul_one]
  have he : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  rw [Frame.puff]
  calc
    _ = ((1/2:ℝ)^n * 2^n) * ((c⁻¹)^n * amount c v) * (F.ratio.val^n*x*y) := by ring
    _ = _ := by rw [ht,he,one_mul]

theorem recover (h : Ample F T K) (hs : Setup F T u) (hK : 0 ≤ K)
    (hc : 1 ≤ c) (hw : Carrier F u r X p.2.2) (hm : IsPoint p.2.2 p.2.1)
    (ha : a₀.val ≤ p.1.val) (hz : Scalar F a₀ z c W) (hv : Reads F u r X false p.1 f c V)
    (d : Vector F) (A : Dual F) (L g : Table.Map ℕ) :
    price F false p.1 p.2.2 * halo F T hK c g (action F T K a₀ hc z d A L) f p =
      amount c p.2.2 * raw F T W V d A L g p := by
  have he := eval hK hs hc hw hm g (action F T K a₀ hc z d A L) f
  refine (congrArg (price F false p.1 p.2.2 * ·) he).trans ?_
  rw [raw,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hp := price_pos F false p.1 p.2.2
  rw [ratio,mul_left_comm (price ..),mul_left_comm (price ..),← mul_assoc (price ..),
    mul_div_cancel₀ _ hp.ne',mul_assoc (F.puff _ * _),patch_value h hs hK hc hw hm ha hz hv]
  exact restore F hc _ _ (marks hs hw hm n) _ _

theorem raw_zero (F : Frame κ) (T : Tuning κ) (W : Values) (d : Vector F)
    (A : Dual F) (L g : Table.Map ℕ) (p : Root) :
    raw F T W 0 d A L g p = 0 := by
  simp [raw,integrand,local_zero]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
