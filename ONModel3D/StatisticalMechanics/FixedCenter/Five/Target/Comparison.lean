module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Endpoint

/-! Combine the averaged transfer in the ordered plan with the trial on
the opposite marginal. The estimates on the retained velocity and the
doubled angular price enter only through two scalar integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target

open MeasureTheory
open Split (avg law plus_weight minus_weight)
open Exchange (Cost high)
open Closure (q p slack)
open Moderate.Exchange (tableGain continuous_tableGain continuous_price)
open Amplify (raised bad edge endpoint)
open Transfer (extra)
open Passage (Ready work price)

variable {N : ℕ+} {D CL : ℝ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Outer.Table N V E} {d : V → ℝ} {t b h Y : ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {l : ℕ}

/-- The actual cost before bounding the exceptional count, the number of
sites, the two integral terms and the near-face term. -/
def fee (A : Cost N D) (CL t c n w u e : ℝ) : ℝ :=
  extra A t * c + p * (D^2 / 2 * c + 2 * endpoint D * (t*n) +
    w + epsilon * (u + (CL - Real.log t) * c) +
    epsilon * Angular.price D (2*epsilon⁻¹) * e)

theorem comparison (A : Cost N D) (hCL : 0 < CL) (P : Outer.Table N V E)
    (r : Ready P.u P.v P.J P.s d D t b h Y π)
    (hs : ∀ e, |P.s e| ≤ t) (hl : Closure.scale l t ≤ 1) :
    let y := fun e => 2^l * P.s e
    avg d (P.positive d) (high P.u P.v P.J P.s l) ≤
      avg d (P.negative d) (A.replacement P.u P.v P.J P.s l t) +
      fee A CL t (∫ z, ((bad h z).card : ℝ) ∂π) (Fintype.card V)
        (∫ s in Set.Icc t (1-t), work P.u P.v P.J y d b h π s)
        (∫ s in Set.Icc t (1-t), price P.u P.v P.J y d (CL - Real.log t) π s)
        (∫ z, edge b d z ∂π) := by
  intro y
  have := r.prob
  have hL : 0 ≤ CL - Real.log t :=
    sub_nonneg.mpr ((Real.log_nonpos r.pos.le (r.lower.trans r.upper)).trans hCL.le)
  have hε := inv_pos.mpr epsilon_pos
  have ht := Amplify.transfer_mean r.net r.box (small_shift r.pos hs hl) (r.pos.trans_le r.lower)
    r.cut r.width hε hL (endpoints (P := P) r) r.order ⟨r.pos.le, r.small⟩
  have hr := replace_integral (P := P) A l r
  have he := r.opt.toIsPlan.integral_fst
    (continuous_tableGain (u := P.u) (v := P.v) P.ferro y).aestronglyMeasurable
  rw [inv_inv] at ht
  change avg d (P.positive d) (fun w => p * tableGain P.u P.v P.J y w) ≤ _
  rw [Split.avg_mul]
  change p * (∫ w, tableGain P.u P.v P.J y w ∂law d (P.positive d)) ≤ _
  rw [← he]
  unfold fee work price
  unfold y at *
  linarith only [hr, mul_le_mul_of_nonneg_left ht p_pos.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target
end
