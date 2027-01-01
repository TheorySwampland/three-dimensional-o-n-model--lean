module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Recover

/-! The physical shell action vanishes off the original support. It is independent of the price width when the two tests represent the same physical values. -/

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

structure Law (F : Frame κ) (u r : ℝ) (a₀ : Wide) (B : Operator) : Prop where
  normal : Normal B
  agree : ∀ {w : Flow.Family} {X : Finset Site} {m : ℕ}, Carrier F u r X w → IsPoint w m →
    ∀ {a b : Wide}, a₀.val ≤ a.val → a₀.val ≤ b.val →
      ∀ f g : Table.Map Flow.Family,
      (∀ v, Carrier F u r X v → Slot.price F a.val v * f v = Slot.price F b.val v * g v) →
      Slot.price F a.val w * B f (a,m,w) = Slot.price F b.val w * B g (b,m,w)

theorem Law.vanish {B : Operator} (h : Law F u r a₀ B)
    (hw : Carrier F u r X w) (hm : IsPoint w m) (ha : a₀.val ≤ a.val)
    (f : Table.Map Flow.Family) (hf : ∀ v, Carrier F u r X v → f v = 0) :
    B f (a,m,w) = 0 := by
  have ht := h.agree hw hm ha ha f 0 (fun v hv => by rw [hf v hv]; rfl)
  rw [map_zero] at ht
  exact mul_left_cancel₀ (Slot.price_pos ..).ne' ht

theorem law (h : Ample F T K) (hs : Setup F T u) (hK : 0 ≤ K) (hc : 1 ≤ c)
    (a₀ : Wide) (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) (L g : Table.Map ℕ) :
    Law F u r a₀ (halo F T hK c g (action F T K a₀ hc z d A L)) := by
  refine ⟨normal F T hK c g (action_normal F T K a₀ hc z d A L),?_⟩
  intro w X m hw hm a b ha hb f f' he
  have hz : Scalar F a₀ z c (evaluate F true a₀ c z) :=
    fun w _ => evaluate_eq F true a₀ hc z w
  have hf : Reads F u r X false a f c (evaluate F false a c f) :=
    fun w _ => evaluate_eq F false a hc f w
  have hg : Reads F u r X false b f' c (evaluate F false a c f) :=
    fun w hw => (he w hw).symm.trans (evaluate_eq F false a hc f w)
  exact (recover (p := (a,m,w)) h hs hK hc hw hm ha hz hf d A L g).trans
    (recover (p := (b,m,w)) h hs hK hc hw hm hb hz hg d A L g).symm

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
