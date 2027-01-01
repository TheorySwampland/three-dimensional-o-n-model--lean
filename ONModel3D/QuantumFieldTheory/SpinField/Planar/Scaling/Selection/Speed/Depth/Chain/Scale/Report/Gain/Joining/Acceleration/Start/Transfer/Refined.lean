module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Action

/-! Apply the analytic action at a registered ball to an exterior reading. Edited legs restore their units before the scalar comparison. -/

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

def localValue (F : Frame κ) (T : Tuning κ) (W V : Values)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) (w : Flow.Family) (q : Flow.Sphere) :=
  if F.touched (tag (w,q)) = 0 then openValue F W d A T.depth V w q
  else L (F.touched (tag (w,q)) - 1) *
    ((F.finer T.finer).val⁻¹^(F.touched (tag (w,q)) - 1) *
      openValue F W d A T.depth V (F.yielded T.finer (tag (w,q))).1 q)

theorem weight_le (hs : Start.Contact.Setup F T u)
    (h : SiteInput F T K u r X p.2.1 p.2.2) :
    |weight F T p| ≤ Passage.refinement F T := by
  obtain ⟨_,ho⟩ := hs.ample
  have hu : 0 ≤ restore F T p :=
    pow_nonneg (inv_pos.mpr (F.finer T.finer).property).le _
  rw [weight,abs_of_nonneg (div_nonneg (mul_nonneg hu (carry_pos ..).le) (carry_pos ..).le),
    div_le_iff₀ (carry_pos ..)]
  exact Passage.refine_pad ho.margins hs.fit h.registered.1 hs.small h.entry p.1

theorem action_value (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (h : SiteInput F T K u r X p.2.1 p.2.2) (ha : a₀.val ≤ p.1.val)
    (hz : Scalar F a₀ z c W) (hv : Reads F u r X false p.1 f c V)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) :
    carry F false p * action F T K a₀ hc z d A L f p =
      amount c p.2.1 * localValue F T W V d A L p.2.1 p.2.2 := by
  have he := action_eval F T K a₀ hc z d A L f p
  dsimp only at he
  refine (congrArg (carry F false p * ·) he).trans ?_
  have ih := opened_correct (K := K) (r := r) hs hc hz d A T.depth
  rw [localValue]
  by_cases ht : p ∈ clear F
  · rw [ite_eq_left ht,ite_eq_left (show F.touched (tag (p.2.1,p.2.2)) = 0 from ht)]
    exact ih false p X (h.untouched ht) ha V f hv
  rw [ite_eq_right ht,ite_eq_right (show F.touched (tag (p.2.1,p.2.2)) ≠ 0 from ht),
    trim,ite_eq_left (weight_le hs h),weight]
  have hh := ih false (moved F T p) X (h.changed hs.fit ht) ha V f hv
  have hm : amount c (moved F T p).2.1 = amount c p.2.1 := by
    rw [amount,amount,moved_marks]
  have hp := carry_pos F false p
  calc
    _ = L (exponent F p) * (restore F T p * (carry F false (moved F T p) *
          opened F T K a₀ hc z d A T.depth false f (moved F T p))) := by field_simp
    _ = _ := by rw [hh,hm,mul_left_comm (restore ..),mul_left_comm (L _)]; rfl

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
