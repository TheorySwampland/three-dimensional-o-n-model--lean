module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Carrier

/-! A scalar interior and an exterior test may use different cutoffs but must read the same word. This identifies the compensated arm before summing over length. -/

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

def amount (c : ℝ) (w : Flow.Family) := c^(count w.2)

def Reads (F : Frame κ) (u r : ℝ) (X : Finset Site) (j : Bool)
    (a : Wide) (f : Table.Map Flow.Family) (c : ℝ) (V : Flow.Family → ℝ) :=
  ∀ w, Carrier F u r X w → price F j a w * f w = amount c w * V w

def Samples (F : Frame κ) (a : Wide) (z : Table.Map Words) (c : ℝ) (V : Flow.Family → ℝ) :=
  ∀ w, Proper F w → price F true a w * z (a,w) = amount c w * V w

def insertAt (F : Frame κ) (V : Flow.Family → ℝ)
    (w : Flow.Family) (q : Flow.Sphere) (i : Fin F.ends.count) (n : ℕ) :=
  F.swell n * (V (Flow.join w (shoot F i q n)) - V w * V (shoot F i q n))

theorem shoot_count (_hf : Fit F) (q : Flow.Sphere) (i : Fin F.ends.count) (n : ℕ) :
    count (shoot F i q n).2 = n := by
  rw [shoot,arm_eq,count_join,count_ring,Pattern.count_at,add_zero]

theorem amount_shoot (hf : Fit F) (q : Flow.Sphere) (i : Fin F.ends.count) (n : ℕ) (c : ℝ) :
    amount c (shoot F i q n) = c^n := by rw [amount,shoot_count hf]

theorem amount_join (c : ℝ) (w v : Flow.Family) :
    amount c (Flow.join w v) = amount c w * amount c v := by
  rw [amount,amount,amount,count_join,pow_add]

variable {p : Place} {j : Bool} {z : Table.Map Words} {f : Table.Map Flow.Family}
    {V : Flow.Family → ℝ}

theorem depth_value (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (hf : Reads F u r X j p.1 f c V) (hz : Samples F p.1 z c V)
    (i : Fin F.ends.count) (n : ℕ) :
    carry F j p * depth F T K j i z f (p,n) =
      amount c p.2.1 * c^n * insertAt F V p.2.1 p.2.2 i n := by
  have ha := hf _ (shoot_carrier hs h ht i n)
  have hw := hf _ h.1
  have hv := hz _ (ht.limb i n)
  change price F true p.1 (shoot F i p.2.2 n) * z (free F i (p,n)) =
    amount c (shoot F i p.2.2 n) * V (shoot F i p.2.2 n) at hv
  rw [amount_shoot hs.fit] at hv
  rw [added,amount_join,amount_shoot hs.fit] at ha
  rw [depth_eval,trim,ite_eq_left (basic_le hs.fit T hs.small h ht j i n),trim,
    ite_eq_left (scalarCost_le hs.fit T ht j i n)]
  simp only [basic,scalarCost,added,free,insertAt]
  have hp := carry_pos F j p
  simp only [free] at hv
  calc
    _ = F.swell n * (price F j p.1 (Flow.join p.2.1 (shoot F i p.2.2 n)) *
        f (Flow.join p.2.1 (shoot F i p.2.2 n)) -
        price F j p.1 p.2.1 * f p.2.1 * (price F true p.1 (shoot F i p.2.2 n) *
          z (p.1,shoot F i p.2.2 n))) := by field_simp; ring
    _ = _ := by rw [ha,hw,hv]; ring

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
