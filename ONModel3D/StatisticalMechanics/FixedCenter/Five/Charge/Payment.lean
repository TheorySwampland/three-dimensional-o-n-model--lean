module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Frame
import Mathlib.Tactic.Positivity

/-! Coordinatewise form of the conditional budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set MeasureTheory Real
open Split (avg)
open Finset

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)

abbrev delta := Moment.shift G.u G.v G.J G.t G.d
abbrev visits := Moment.visitAvg G.u G.v G.J G.t G.d
abbrev tail (i : V) := Moment.tailAvg G.u G.v G.J G.t G.d i G.K

theorem delta_nonneg (i : V) : 0 ≤ G.delta i :=
  Moment.shift_nonneg G.u G.v G.net.strength G.t G.box i

theorem visits_nonneg (i : V) : 0 ≤ G.visits i :=
  integral_nonneg_of_ae ((G.left.ae_mem G.box).mono fun _ hx =>
    Angular.visits_nonneg G.net G.t hx.1 i)

theorem tail_nonneg (i : V) : 0 ≤ G.tail i :=
  integral_nonneg_of_ae ((G.left.ae_mem G.box).mono fun _ hx =>
    Angular.tail_nonneg G.net G.t hx.1 i G.K)

def payment (k : ℝ) (i : V) :=
  (if G.r ≤ G.d i then k ^ (1-G.ℓ) * (G.d i ^ (-1-G.ℓ) * G.delta i)
    else 1 + G.visits i / G.d i) + G.r ^ (-G.ℓ) * (G.tail i + exp (-G.K))

theorem payment_nonneg {k : ℝ} (hk : 1 ≤ k) (i : V) : 0 ≤ G.payment k i := by
  have hd := G.delta_nonneg i
  have hv := G.visits_nonneg i
  have ht := G.tail_nonneg i
  have hi := G.box.pos i
  have hr := G.hr
  have hp := zero_le_one.trans hk
  unfold payment
  split <;> positivity

theorem payment_sum (k : ℝ) :
    ∑ i, G.payment k i = budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  simp only [budget, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt G.r (G.d i) with h | h
  · simp only [payment, delta, tail, Moment.shift, Moment.tailAvg, ite_eq_left h,
      ite_eq_right (not_lt.mpr h), add_zero]
  · simp only [payment, visits, tail, Moment.visitAvg, Moment.tailAvg, ite_eq_left h,
      ite_eq_right (not_le.mpr h), mul_zero, zero_add]

theorem budget_nonneg {k : ℝ} (hk : 1 ≤ k) :
    0 ≤ budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  rw [← G.payment_sum]
  exact sum_nonneg fun i _ => G.payment_nonneg hk i

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
