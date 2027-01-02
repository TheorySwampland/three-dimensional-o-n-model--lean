module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Payment
import Mathlib.Tactic.Linarith

/-! Account for all events, predictions and earlier records on a single original trial. Both families of alarm moments use the same geometric factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}


open Real (exp)
open Precision.Forest (value)
open Precision.Portion (UnitTest ratio excess)
open Sweep (kept kept_bounded)

variable {P : I → Sample v → ℝ} {e : ℝ}

structure Account (v : Volume ν A U m) (κ δ e : ℝ) (P : I → Sample v → ℝ) where
  prior : I → Evidence v.State
  short : I → Evidence v.State
  alarm : I → Sample v → ℝ
  level : I → ℕ
  route : ∀ i, Route v.weight (prior i) (short i) (P i) (alarm i) δ
  floor : ∀ i, Floor v.weight (short i) κ
  order : ∀ i j, i ≠ j → level j ≤ level i →
    Recorded (prior i) (P j) ∧ Recorded (prior i) (alarm j) ∧ (short j).Adds (prior i)
  raw : ∀ s, moment v.weight.law alarm s ≤ exp e * δ^s.card
  reports : ∀ s, moment v.weight.law (fun i => predicted v.weight (short i) (alarm i)) s ≤
    exp e * δ^s.card

theorem Account.bound (h : Account v κ δ e P) (h₀ : 0 ≤ e) (hk : 0 < κ) (hd : 0 < δ)
    (hr : 0 < r) (hu : r ≤ 1) (he : 3*δ ≤ r^4)
    (hp : ∀ i, (∫ x, P i x ∂v.weight.law) ≤ κ * δ) (S : Finset I) :
    moment v.weight.law P S ≤ exp e * (2*r)^S.card := by
  let B := h.alarm
  let Y i := predicted v.weight (h.short i) (B i)
  let H i := bill δ (Y i)
  have h₁ : δ ≤ r^2 := (show δ ≤ 3*δ from by linarith).trans
    (he.trans (pow_le_pow_of_le_one hr.le hu (by decide : 2 ≤ 4)))
  have h₂ := h₁.trans (pow_le_one₀ hr.le hu)
  have hU {f : Sample v → ℝ} (hf : Bounded f) : UnitTest f :=
    ⟨hf.measurable,hf.lower,hf.upper⟩
  have hb i := (h.route i).bounded
  have hf i := (h.route i).test
  have hy i : Bounded (Y i) := (hb i).average _
  have hh i : UnitTest (H i) := hU (bounded_bill hd.le (hy i))
  have ht i : Recorded (h.short i) (H i) := predicted_recorded _ _ _ _
  have hx := Precision.Portion.excess_test (fun i => hU (hf i)) (fun i => hU (hb i))
  have hc : Moment (discount v.weight.law e) (fun i => H i) (r^4) := by
    refine (bill_finite hd.le hy (discounted.mpr h.reports)).mono ?_ ?_
    · exact add_nonneg (mul_nonneg zero_le_two hd.le) hd.le
    linarith only [he]
  rw [two_mul]
  refine discounted.mp (discount_mismatch h₀ (fun i => hU (hf i)) (fun i => hU (hb i))
    hh hd (fun i => bill_floor hd.le h₂ (hy i)) hr hr
    (inward (level := h.level) hx hh hd (fun i => bill_floor hd.le h₂ (hy i))
      (fun i => (ht i).mono (h.route i).retained) ?_ ?_)
    ((discounted.mpr h.raw).mono hd.le h₁) hc) S
  · intro i j hij hj
    obtain ⟨hi,hj,hs⟩ := h.order i j hij hj
    refine ⟨fun x y hv => ?_,(ht j).mono hs⟩
    rw [Precision.Portion.excess,Precision.Portion.excess,hi x y hv,hj x y hv]
  intro i x
  have hY := kept_bounded (hf i) (hb i)
  refine le_trans ?_ ((h.route i).short hk (h.floor i) (hp i) x)
  refine integral_mono (hx i).integrable (hY.integrable _) fun y =>
    max_le ?_ (hY.lower y)
  rw [kept,mul_sub,mul_one]
  exact sub_le_sub_left (mul_le_of_le_one_left ((hb i).lower y) ((hf i).upper y)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
