module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Read

/-! A fixed scalar table on disconnected components and an arbitrary exterior test. The latter can include further observations and need not represent the physical law. -/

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

abbrev Values := Flow.Family → ℝ

def connected (F : Frame κ) (W V : Values) (w : Flow.Family) (q : Flow.Sphere)
    (i : Fin F.ends.count) (n : ℕ) :=
  F.swell n * (V (Flow.join w (shoot F i q n)) - V w * W (shoot F i q n))

def plain (F : Frame κ) (W V : Values) (d : Vector F) (w : Flow.Family)
    (q : Flow.Sphere) : ℝ :=
  ∑' n : ℕ, (1/2)^n * ∑ i, d i * connected F W V w q i n

variable {p : Place} {j : Bool} {z : Table.Map Words} {f : Table.Map Flow.Family}
    {W V : Values}

theorem exterior_value (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (hf : Reads F u r X j p.1 f c V) (hz : Samples F p.1 z c W)
    (i : Fin F.ends.count) (n : ℕ) :
    carry F j p * depth F T K j i z f (p,n) =
      amount c p.2.1 * c^n * connected F W V p.2.1 p.2.2 i n := by
  have ha := hf _ (shoot_carrier hs h ht i n)
  have hw := hf _ h.1
  have hv := hz _ (ht.limb i n)
  change price F true p.1 (shoot F i p.2.2 n) * z (free F i (p,n)) =
    amount c (shoot F i p.2.2 n) * W (shoot F i p.2.2 n) at hv
  rw [amount_shoot hs.fit] at hv
  rw [added,amount_join,amount_shoot hs.fit] at ha
  rw [depth_eval,trim,ite_eq_left (basic_le hs.fit T hs.small h ht j i n),trim,
    ite_eq_left (scalarCost_le hs.fit T ht j i n)]
  simp only [basic,scalarCost,added,free,connected]
  have hp := carry_pos F j p
  simp only [free] at hv
  calc
    _ = F.swell n * (price F j p.1 (Flow.join p.2.1 (shoot F i p.2.2 n)) *
        f (Flow.join p.2.1 (shoot F i p.2.2 n)) -
        price F j p.1 p.2.1 * f p.2.1 * (price F true p.1 (shoot F i p.2.2 n) *
          z (p.1,shoot F i p.2.2 n))) := by field_simp; ring
    _ = _ := by rw [ha,hw,hv]; ring

theorem plain_value (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (hf : Reads F u r X j p.1 f c V) (hz : Samples F p.1 z c W)
    (hc : 1 ≤ c) (d : Vector F) :
    carry F j p * terminal F T K j hc z d f p =
      amount c p.2.1 * plain F W V d p.2.1 p.2.2 := by
  rw [terminal_eval,plain,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (carry ..),mul_left_comm (carry ..),mul_left_comm (carry ..),
    exterior_value hs h ht hf hz,inv_pow]
  have hp := one_pos.trans_le hc
  field_simp

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
