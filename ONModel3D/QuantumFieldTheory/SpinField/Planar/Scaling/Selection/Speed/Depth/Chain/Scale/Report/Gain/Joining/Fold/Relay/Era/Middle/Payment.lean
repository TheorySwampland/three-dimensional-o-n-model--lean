module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Fare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the price of an exterior product linear in its own test norm at every stopping radius. The exponential rate is chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Real Critical
open scoped Topology

variable {κ : Type} [Fintype κ] {H σ : ℝ} {j : ℕ}

def first (d : Fee κ) (H σ : ℝ) (j : ℕ) (r : Spacing) :=
  exp (σ*j)*(r.val^3*d.top (price d H) (6*exp (σ*j)) (exp (-σ*j)))

def later (d : Fee κ) (H σ : ℝ) (j : ℕ) :=
  exp (σ*j)*d.cut (price d H) (exp (-σ*j))

theorem initial (hσ : 0 < σ) (d : Fee κ) (L : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, r.val ≤ L*(j:ℝ)^k →
      ∀ H ≥ 1, first d H σ j r ≤ H*exp (4*σ*j) := by
  let A := price d 1*d.a.T*6
  filter_upwards [Clock.polynomial hσ (L^3) (k*3),Clock.large hσ (A+1)]
    with j hv ht r hr H hH
  have hh : r.val^3 ≤ exp (σ*j) := by
    rw [pow_mul,← mul_pow] at hv
    exact (pow_le_pow_left₀ r.property.le hr _).trans hv
  have hu : d.top (price d H) (6*exp (σ*j)) (exp (-σ*j)) ≤ H*exp (σ*j)*exp (σ*j) := by
    have he : exp (-σ*j) ≤ H*exp (σ*j) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_self hσ.le)
        (Nat.cast_nonneg _))).trans (le_mul_of_one_le_left (Real.exp_pos _).le hH)
    have h₁ := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (zero_le_one.trans hH) (Real.exp_pos (σ*j)).le)
    unfold A price at h₁
    unfold Fee.top price
    linarith only [h₁,he]
  rw [first]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hu (pow_nonneg r.property.le 3)).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) (Real.exp_pos _).le).trans_eq ?_
  have he : exp (4*σ*(j:ℝ)) = exp (σ*j)*exp (σ*j)*exp (σ*j)*exp (σ*j) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem subsequent (hσ : 0 < σ) (d : Fee κ) :
    ∀ᶠ j : ℕ in atTop, ∀ H ≥ 1, later d H σ j ≤ H*exp (4*σ*j) := by
  let A := Clock.mult d * price d 1 * d.a.T * d.u.M + |Clock.mult d|
  filter_upwards [Clock.large (show 0 < 3*σ by positivity) A] with j hj H hH
  have he : exp (-σ*j) ≤ H := (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (Nat.cast_nonneg _))).trans hH
  have hh : d.cut (price d H) (exp (-σ*j)) ≤ H*A := by
    rw [Clock.cut_eq]
    refine (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left he (abs_nonneg _)))).trans_eq ?_
    unfold A price
    ring
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hj (zero_le_one.trans hH))) (Real.exp_pos (σ*j)).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem payable (d : Fee κ) :
    ∀ᶠ j : ℕ in atTop, ∀ H ≤ exp j, price d H ≤ exp (2*j) := by
  filter_upwards [Clock.large zero_lt_one (price d 1)] with j hj H hH
  rw [one_mul] at hj
  have hδ := (Layout.precision_pos d.u).le
  have hp : 0 ≤ price d 1 :=
    mul_nonneg (add_nonneg zero_le_one hδ) (mul_nonneg zero_le_one (zero_le_one.trans d.u.forward.1))
  rw [two_mul,Real.exp_add]
  exact le_trans (le_of_eq (show price d H = H * price d 1 by unfold price; ring))
    ((mul_le_mul_of_nonneg_right hH hp).trans (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
