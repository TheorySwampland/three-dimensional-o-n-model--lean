module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Iteration
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The iteration for a mixture of true magnetic points and actual markers.
A terminal remainder is sent to zero before changing the number of balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open scoped Topology

variable {I : Type*} [DecidableEq I] [Fintype I]
    {Q : Finset I → (I → ℕ) → ℝ} {A C ρ : ℝ}

/-- With exact magnetic points some legs have no terminal annulus. For
each fixed number of slots only, a crude joint moment bound controls the
residual term. The constant may depend arbitrarily on the active set. -/
structure UnboundedDepth (Q : Finset I → (I → ℕ) → ℝ) (A C ρ : ℝ) : Prop where
  cost : 0 ≤ A
  cap : 0 ≤ C
  rate : 0 ≤ ρ
  small : A * ρ < 1
  joint : ∀ m, Q ∅ m ≤ ρ ^ (∑ j, m j)
  rough : ∀ S, ∃ D, ∀ m, Q S m ≤ D * ρ ^ (∑ j, m j)
  step : ∀ S i, i ∉ S → ∀ m,
    Q (insert i S) m ≤ C * Q S m + A * Q (insert i S) (advance m i)

theorem UnboundedDepth.bound (h : UnboundedDepth Q A C ρ) (S : Finset I) :
    ∀ m, Q S m ≤ (C / (1 - A * ρ)) ^ S.card * ρ ^ (∑ j, m j) := by
  let B := C / (1 - A * ρ)
  have hd := sub_pos.mpr h.small
  have he : C + A * B * ρ = B := by
    have hmul : B * (1 - A * ρ) = C := div_mul_cancel₀ C hd.ne'
    linarith only [hmul]
  induction S using Finset.induction_on with
  | empty =>
    intro m
    simpa only [card_empty, pow_zero, one_mul] using h.joint m
  | @insert i S hi ih =>
    obtain ⟨D, hD⟩ := h.rough (insert i S)
    have hb : 0 ≤ B := div_nonneg h.cap hd.le
    have aux (n : ℕ) : ∀ m, Q (insert i S) m ≤
        (B ^ (S.card+1) + D * (A*ρ)^n) * ρ ^ (∑ j, m j) := by
      induction n with
      | zero =>
        intro m
        rw [pow_zero, mul_one]
        exact (hD m).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (pow_nonneg hb _)) (pow_nonneg h.rate _))
      | succ n hn =>
        intro m
        have hn' := hn (advance m i)
        rw [sum_advance] at hn'
        refine (h.step S i hi m).trans ((add_le_add
          (mul_le_mul_of_nonneg_left (ih m) h.cap)
          (mul_le_mul_of_nonneg_left hn' h.cost)).trans_eq ?_)
        change C * (B ^ S.card * _) + _ = _
        rw [pow_succ' B, pow_succ ρ, pow_succ (A*ρ)]
        linear_combination (B ^ S.card * ρ ^ (∑ j, m j)) * he

    intro m
    rw [card_insert_of_notMem hi]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg h.cost h.rate) h.small
    have hlim : Tendsto (fun n => (B ^ (S.card+1) + D * (A*ρ)^n) * ρ ^ (∑ j, m j))
        atTop (𝓝 (B ^ (S.card+1) * ρ ^ (∑ j, m j))) := by
      simpa only [mul_zero, add_zero] using
        ((ht.const_mul D).const_add (B ^ (S.card+1))).mul_const (ρ ^ (∑ j, m j))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => aux n m)

theorem UnboundedDepth.initial (h : UnboundedDepth Q A C ρ) (S : Finset I) :
    Q S 0 ≤ (C / (1 - A * ρ)) ^ S.card := by
  simpa only [Pi.zero_apply, sum_const_zero, pow_zero, one_mul, mul_one] using h.bound S 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
