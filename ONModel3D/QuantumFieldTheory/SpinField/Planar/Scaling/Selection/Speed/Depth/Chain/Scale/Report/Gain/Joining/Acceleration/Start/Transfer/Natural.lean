module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Refined

/-! If two exterior tests give the same physical value on the original support, the local action gives the same result at both widths. -/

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

open Passage (SiteOpen)

variable {D : Bool → Kernel} {d : Vector F} {A : Dual F} {W V : Values}
    {p : Place} {j : Bool} {a₀ : Wide} {z f : Table.Map Flow.Family}

open Passage (SiteInput)

theorem local_zero (F : Frame κ) (T : Tuning κ) (W : Values) (d : Vector F)
    (A : Dual F) (L : Table.Map ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    localValue F T W 0 d A L w q = 0 := by
  simp [localValue,open_zero]

theorem action_support (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (h : SiteInput F T K u r X p.2.1 p.2.2) (ha : a₀.val ≤ p.1.val)
    (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) (L : Table.Map ℕ)
    (f : Table.Map Flow.Family) (hf : ∀ v, Carrier F u r X v → f v = 0) :
    action F T K a₀ hc z d A L f p = 0 := by
  have hz : Scalar F a₀ z c (evaluate F true a₀ c z) :=
    fun w _ => evaluate_eq F true a₀ hc z w
  have hv : Reads F u r X false p.1 f c 0 := fun w hw => by
    rw [hf w hw,mul_zero]
    exact (mul_zero _).symm
  have ht := action_value hs hc h ha hz hv d A L
  rw [local_zero,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (carry_pos ..).ne'

theorem action_natural (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (h : SiteInput F T K u r X w q) {a b : Wide}
    (ha : a₀.val ≤ a.val) (hb : a₀.val ≤ b.val) (z : Table.Map Flow.Family)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) (f g : Table.Map Flow.Family)
    (he : ∀ v, Carrier F u r X v → Slot.price F a.val v * f v = Slot.price F b.val v * g v) :
    carry F false (a,w,q) * action F T K a₀ hc z d A L f (a,w,q) =
      carry F false (b,w,q) * action F T K a₀ hc z d A L g (b,w,q) := by
  have hz : Scalar F a₀ z c (evaluate F true a₀ c z) :=
    fun w _ => evaluate_eq F true a₀ hc z w
  have hf : Reads F u r X false a f c (evaluate F false a c f) :=
    fun w _ => evaluate_eq F false a hc f w
  have hg : Reads F u r X false b g c (evaluate F false a c f) :=
    fun w hw => (he w hw).symm.trans (evaluate_eq F false a hc f w)
  exact (action_value (p := (a,w,q)) hs hc h ha hz hf d A L).trans
    (action_value (p := (b,w,q)) hs hc h hb hz hg d A L).symm

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
