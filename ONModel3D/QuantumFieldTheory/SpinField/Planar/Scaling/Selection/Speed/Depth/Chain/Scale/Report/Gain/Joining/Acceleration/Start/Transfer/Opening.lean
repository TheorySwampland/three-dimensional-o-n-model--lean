module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Analytic

/-! The normal kernel implements the unweighted finite opening expansion exactly on every registered support. This identity holds for arbitrary exterior observations. -/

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

theorem opened_correct (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (hz : Scalar F a₀ z c W) (d : Vector F) (A : Dual F) (n : ℕ) :
    Correct F K u r a₀ c W d A n (opened F T K a₀ hc z d A n) := by
  induction n with
  | zero => exact start_correct hs hc hz d A
  | succ n ih =>
    intro j p X h ha V f hv
    by_cases hb : p ∈ blocked F
    · have he := opened_step (K := K) T hc hb n d A a₀ z f j
      dsimp only at he
      refine (congrArg (carry F j p * ·) he).trans ?_
      rw [openValue,ite_eq_left (show tag (p.2.1,p.2.2) ∈ F.blocked from hb),
        mul_sub,mul_sub,mul_sub,ih.bypass_value h hb hs.fit ha hv]
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_left_comm c (A b),mul_left_comm (carry ..) (A b),ih.cuts h hb hs ha hv hz,
        mul_left_comm (amount ..) (A b)]
    have ht : Terminal F K p.2 := by
      have he := h.opens
      rw [Opens,ite_eq_right (show tag (p.2.1,p.2.2) ∉ F.blocked from hb)] at he
      exact he
    have hu : opened F T K a₀ hc z d A (n+1) j f p =
        terminal F T K j hc (extend F a₀ z) d f p := by
      rw [opened]
      exact (select_eval (blocked_meas F) _ _ f p).trans (ite_eq_right hb)
    rw [open_clear W V d A _ (show tag (p.2.1,p.2.2) ∉ F.blocked from hb)]
    exact (congrArg (carry F j p * ·) hu).trans (plain_value hs h.registered ht hv
      (extend_samples ha z hz) hc d)

def evaluate (F : Frame κ) (j : Bool) (a : Wide) (c : ℝ)
    (z : Table.Map Flow.Family) (w : Flow.Family) := price F j a w * z w / amount c w

theorem evaluate_eq (F : Frame κ) (j : Bool) (a : Wide) (hc : 1 ≤ c)
    (z : Table.Map Flow.Family) (w : Flow.Family) :
    price F j a w * z w = amount c w * evaluate F j a c z w := by
  have hp : 0 < amount c w := pow_pos (one_pos.trans_le hc) _
  exact (mul_div_cancel₀ _ hp.ne').symm

theorem opened_support (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (h : SiteOpen F K u r X n p.2.1 p.2.2) (ha : a₀.val ≤ p.1.val)
    (d : Vector F) (A : Dual F) (z f : Table.Map Flow.Family) (j : Bool)
    (hf : ∀ w, Carrier F u r X w → f w = 0) :
    opened F T K a₀ hc z d A n j f p = 0 := by
  have hz : Scalar F a₀ z c (evaluate F true a₀ c z) :=
    fun w _ => evaluate_eq F true a₀ hc z w
  have hv : Reads F u r X j p.1 f c 0 := fun w hw => by rw [hf w hw,mul_zero]; exact (mul_zero _).symm
  have he := opened_correct hs hc hz d A n j p X h ha 0 f hv
  rw [open_zero,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (carry_pos ..).ne'

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
