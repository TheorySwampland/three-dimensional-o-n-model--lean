module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Moment

/-! Pointwise consequences of the decision at a site. When the linear
prediction is tested, the fourth-power bound keeps the denominator
away from zero on the accepted event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

open Sweep (avg_add avg_mono avg_const_mul avg_const)

variable {M U z : ℝ} {F w : Table T R N}

theorem accept_X (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (test : P.byTwo j = false)
    (x : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    accept hab H P ω σ (P.atSite j x) ↔
      enter hab H P ω σ (P.atSite j x) ∧ P.lower j ≤ X hab H P j x ω σ := by
  rw [accept_iff]
  unfold statistic
  simp only [stage_atSite, Plan.site_atSite, test, Bool.false_eq_true, ite_false, X, pre]

theorem accept_A (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (test : P.byTwo j = true)
    (x : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    accept hab H P ω σ (P.atSite j x) ↔
      enter hab H P ω σ (P.atSite j x) ∧ P.lower j ≤ A hab H P j x ω σ := by
  rw [accept_iff]
  unfold statistic
  simp only [stage_atSite, Plan.site_atSite, test, ite_true, A, pre]

theorem quotient {l x y : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : x^4 ≤ y) :
    x^2 / y ≤ 1 / l^2 := by
  have hp := hl.trans_le hx
  rw [div_le_div_iff₀ ((pow_pos hp 4).trans_le hy) (by positivity), one_mul]
  calc
    _ ≤ x^2 * x^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hx 2) (sq_nonneg _)
    _ = x^4 := by ring
    _ ≤ y := hy

namespace Observation

variable (o : Observation hab H P j c)
include o

theorem tame_penalty (x : T) (ω : Tape T R) : Tame (penalty hab H P j x ω) := by
  have hX := (signal_X hab o.cont P j).tame x ω
  have hA := (signal_A hab o.cont P j).tame x ω
  have hl := o.valid.2.2 j
  refine ⟨Measurable.ite (measurableSet_accept hab H P ω (P.atSite j x) o.cont)
    (measurable_const.add (hX.sq.1.div hA.1)) measurable_const,
    1 + max (1 / P.lower j ^ 2) (1 / P.lower j), ?_⟩
  intro σ
  obtain ⟨hx, hx', ha, -⟩ := o.point x ω σ
  unfold penalty
  split
  · rename_i hs
    have hp := (pow_nonneg hx 4).trans ha
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + X hab H P j x ω σ ^ 2 / A hab H P j x ω σ)]
    apply add_le_add le_rfl
    cases ht : P.byTwo j with
    | false =>
      exact le_max_of_le_left (quotient hl ((accept_X hab H ht x ω σ).mp hs).2 ha)
    | true =>
      apply le_max_of_le_right
      exact div_le_div₀ zero_le_one (pow_le_one₀ hx hx') hl ((accept_A hab H ht x ω σ).mp hs).2
  · rw [abs_zero]
    positivity

theorem regular (test : P.byTwo j = false) (hl : P.lower j ≤ 1) :
    avg H P (penalty hab H P j) ≤ 2 / P.lower j ^ 2 * avg H P (entrance hab H P j) := by
  have he := entry_weight hab o.cont P j
  rw [← avg_const_mul]
  apply avg_mono o.cont o.valid o.tame_penalty
    (fun x ω => (weight_tame he x ω).const_mul (2 / P.lower j ^ 2))
  intro x ω σ
  have hp := o.valid.2.2 j
  unfold penalty
  split
  · rename_i hs
    obtain ⟨h₁, h₂⟩ := (accept_X hab H test x ω σ).mp hs
    rw [entrance, ite_eq_left h₁, mul_one, show (2:ℝ) = 1 + 1 by norm_num, add_div]
    exact add_le_add ((one_le_div (by positivity)).mpr (pow_le_one₀ hp.le hl))
      (quotient hp h₂ (o.point x ω σ).2.2.1)
  · exact mul_nonneg (by positivity) (he.nonneg _ _ _)

end Observation

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
