module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Bit

/-! The ordinary sign covariance is the open mass and is bounded independently of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open Stiffness.Frozen (union prob prob_mono spot Allowed graph_le)
variable [Fintype T] [DecidableEq T]

open Stiffness.Frozen (extra extra_mem success success_le signAt)
variable {a g : T → ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open FixedCenter.Large.Radial (toUnit unit_toUnit)
open FixedCenter.Large.Wick (signed energy)
open Stiffness.Mark (signMean signSum mass)

theorem mean (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (f : (T → ℤˣ) → ℝ) :
    signMean (High.J β p) g f a = (wire p).mean (strength β p a g) (f ∘ encode T) := by
  rw [signMean, mass, signSum, signSum, div_div_div_cancel_right₀ (by positivity)]
  conv_lhs =>
    lhs
    rw [← Equiv.sum_comp (encode T)]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp (encode T)]
  simp only [Wiring.mean, chance, Function.comp_apply, one_mul, ← mul_div_assoc, ← Finset.sum_div]
  rfl

theorem covariance (hβ : 0 ≤ β) (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i)
    (p : Site →+ T) (x y : T) :
    Displacement.covariance (High.J β p) g a x y = cov β p a g x y := by
  have h : |cov β p a g x y| = _ := abs_of_nonneg (cov_nonneg hβ ha hg p x y)
  simp only [Displacement.covariance, mean, Function.comp_def, encode_sign]
  exact h

theorem mean_bound {f : (T → Bool) → ℝ} (hf : ∀ b, |f b| ≤ 1)
    (β : ℝ) (p : Site →+ T) (a g : T → ℝ) :
    |(wire p).mean (strength β p a g) f| ≤ 1 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum fun b _ => ?_).trans_eq ((wire p).sum_chance (strength β p a g))
  rw [abs_mul, abs_of_pos (Wiring.chance_pos ..)]
  exact mul_le_of_le_one_left (Wiring.chance_pos ..).le (hf b)

theorem cov_le_two (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (x y : T) :
    cov β p a g x y ≤ 2 := by
  have h (x : T) := mean_bound (fun b => (Stiffness.Frozen.abs_signAt b (some x)).le) β p a g
  have hxy := mean_bound (f := fun b => signAt b (some x) * signAt b (some y))
    (fun b => by rw [abs_mul, Stiffness.Frozen.abs_signAt, Stiffness.Frozen.abs_signAt, one_mul])
    β p a g
  rw [cov]
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul]
  exact (add_le_add hxy (mul_le_mul (h x) (h y) (abs_nonneg _) zero_le_one)).trans_eq
    (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
