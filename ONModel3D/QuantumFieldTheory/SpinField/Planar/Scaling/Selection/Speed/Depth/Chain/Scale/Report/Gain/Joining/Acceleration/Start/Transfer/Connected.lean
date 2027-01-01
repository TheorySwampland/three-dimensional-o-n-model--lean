module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value

/-! After cancellation of the mark discount the full terminal action is the connected insertion. The two compensated factors are normalized before summation. -/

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

def inward (F : Frame κ) (V : Flow.Family → ℝ) (d : Vector F) (w : Flow.Family)
    (q : Flow.Sphere) : ℝ :=
  ∑' n : ℕ, (1/2)^n * ∑ i, d i * insertAt F V w q i n

variable {p : Place} {j : Bool} {z : Table.Map Words} {f : Table.Map Flow.Family}
    {V : Flow.Family → ℝ}

theorem terminal_value (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (hf : Reads F u r X j p.1 f c V) (hz : Samples F p.1 z c V)
    (hc : 1 ≤ c) (d : Vector F) :
    carry F j p * terminal F T K j hc z d f p =
      amount c p.2.1 * inward F V d p.2.1 p.2.2 := by
  rw [terminal_eval,inward,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (carry ..),mul_left_comm (carry ..),mul_left_comm (carry ..),
    depth_value hs h ht hf hz,inv_pow]
  have hp := one_pos.trans_le hc
  field_simp

theorem inward_sum (F : Frame κ) (V : Flow.Family → ℝ) (d : Vector F) (w : Flow.Family)
    (q : Flow.Sphere) :
    inward F V d w q = ∑' n : ℕ, ∑ i, d i * (F.ratio.val^3)^(n+1) *
      (V (Flow.join w (shoot F i q n)) - V w * V (shoot F i q n)) := by
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [insertAt,Frame.swell,pow_mul]
  have he : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((1/2:ℝ)^n * 2^n) * (d i * (F.ratio.val^3)^(n+1) *
        (V (Flow.join w (shoot F i q n)) - V w * V (shoot F i q n))) := by ring
    _ = _ := by rw [he,one_mul]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
