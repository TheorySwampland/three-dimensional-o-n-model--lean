module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cut
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A vector of the stationary letter law with exponential budgets in
all moments is a regular test. Its polynomial prices are at most a
constant times the budget, and its root gradient is the gradient of the
canonical layers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory Reference
open Feedback (layer_norm)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Plane (price)
open Letter.Packet (piece)
open Meet.Reading (Hilbert cubes)
open Meet.Reading.Orbit (source)
open Real (exp)
open LocalTest (regular)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem model_positive (S : Finset Site) (x : ↥S → A) : 0 < entries v.q S x :=
  Meet.Reading.Reverse.positive v.fixed S x

theorem regular_budget {W : Hilbert v.q} {d D : ℕ → ℝ}
    (h : ∀ k, 0 < k → 0 < d k ∧ Decays v.q (2*k) (d k) (D k) (canon (model_positive v) W)) :
    W ∈ regular v.fixed := by
  have h₁ := h 1 one_pos
  rw [← summed_canon (model_positive v) le_rfl h₁.1 h₁.2]
  exact regular_layers v.fixed h

theorem model_gradient {x : regular v.fixed} {d D : ℝ} (hd : 0 < d)
    (h : Decays v.q 2 d D (canon (model_positive v) x.val))
    (hz : Carrier.gradient v.homogeneous (canon (model_positive v) x.val) 0 = 0) :
    Meet.Restart.Layer.gradient v.homogeneous v.estimates 0 x = 0 := by
  refine Subtype.ext ?_
  rw [← (canon_gradient (model_positive v) x.val v.homogeneous hd le_rfl h 0).unique
    (Meet.Restart.Layer.gradient_sum v.homogeneous v.estimates 0 x),hz]
  rfl

private theorem piece_budget {x : regular v.fixed} {d D : ℝ} (hd : 0 < d)
    (h : Decays v.q 2 d D (canon (model_positive v) x.val)) (n : ℕ) :
    ‖(piece x n).val‖ ≤ 2*exp d*D*exp (-(d*n)) := by
  let hq := model_positive v
  have hn : ‖x.val‖ ≤ D := norm_budget hq (k := 1) le_rfl hd h
  have hD : 0 ≤ D := (norm_nonneg _).trans hn
  have he : ‖(Hilbert.sample v.q hq).localize ∅ x.val‖ ≤ D := (localize_le hq ∅ _).trans hn
  have hl (r : ℕ) : ‖(Hilbert.tests v.q).expand (box r) (canon hq x.val r)‖ ≤ D*exp (-(d*r)) := by
    refine (layer_norm (k := 1) le_rfl r).trans ?_
    have h₁ := (h.summable.le_tsum r fun _ _ =>
      mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg).trans h.bound
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
    exact h₁
  cases n with
  | zero =>
    refine he.trans ?_
    have h₁ : 1 ≤ exp d := Real.one_le_exp hd.le
    rw [Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    nlinarith only [h₁,hD]
  | succ r =>
    have hs : (piece x (r+1)).val = (Hilbert.sample v.q hq).localize (box r) x.val -
        (Hilbert.sample v.q hq).localize (cubes.box r) x.val := rfl
    have hp : 2*exp d*D*exp (-(d*((r+1 : ℕ):ℝ))) = 2*D*exp (-(d*r)) := by
      have h₁ : exp d*exp (-(d*((r+1 : ℕ):ℝ))) = exp (-(d*r)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [← h₁]
      ring
    rw [hp,hs]
    have hh := hl r
    rw [expand_canon] at hh
    cases r with
    | zero =>
      rw [inner,sub_zero] at hh
      rw [Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one] at hh ⊢
      refine (norm_sub_le _ _).trans ((add_le_add hh he).trans_eq (two_mul D).symm)
    | succ r =>
      refine hh.trans ?_
      have : 0 ≤ D*exp (-(d*((r+1 : ℕ):ℝ))) := by positivity
      linarith only [this]

omit [Nonempty A] v in
/-- The constant depends on the rate and the order only. -/
theorem price_budget {d : ℝ} (hd : 0 < d) (j : ℕ) : ∃ C ≥ (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {D : ℝ} {x : regular v.fixed},
      Decays v.q 2 d D (canon (model_positive v) x.val) → price v x j ≤ C*D := by
  have hs : Summable fun n : ℕ => ((n:ℝ)+1)^j*exp (-(d*n)) := by
    have h₁ := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul j hd)
    refine (h₁.mul_left (exp d)).congr fun n => ?_
    have h₂ : exp d*exp (-d*((n+1 : ℕ):ℝ)) = exp (-(d*n)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← h₂]
    push_cast
    ring
  refine ⟨2*exp d*∑' n : ℕ, ((n:ℝ)+1)^j*exp (-(d*n)),
    mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity),?_⟩
  intro A _ _ _ _ Q Δ m v D x h
  have h₁ := (hs.mul_left (2*exp d*D))
  have h₂ (n : ℕ) : Meet.Reading.Orbit.weight j n * ‖(piece x n).val‖ ≤
      2*exp d*D*(((n:ℝ)+1)^j*exp (-(d*n))) := by
    refine (mul_le_mul_of_nonneg_left (piece_budget v hd h n)
      (zero_le_one.trans (Meet.Reading.Orbit.weight_one j n))).trans_eq ?_
    change ((n:ℝ)+1)^j*_ = _
    ring
  refine ((Meet.Restart.Layer.slice_summable v.fixed x j).tsum_le_tsum h₂ h₁).trans_eq ?_
  rw [tsum_mul_left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
