module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Exceptional
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Plan

/-! Integration of the two signs of the exponential test. The main term
pays for enumeration of every candidate subfamily, while the exceptional
term uses the actual probability of the global deviation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory Stiffness.Mark PhaseDiagram
open PhaseDiagram.Scalar (badRate)
open Real (exp)
open Direction (north)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h m t B : ℝ} {p : Site →+ T} {k : ℕ} {S : Finset T} {v : Spin N}

namespace Plan

variable (Q : Plan m B)

private theorem one_side (hm : 0 < m) (hu : projected v m ∈ Set.Icc (0:ℝ) 1)
    (hv : m/2 ≤ projected v m)
    (hl : k * Q.r^3 ≤ S.card) (hr : S.card ≤ k * (2*Q.r+1)^3)
    (ht : |t| = 4*Q.t)
    (hG : (∫ σ, score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ))
      ∂Ghost.law N β p h) ≤ exp (B * (Q.r:ℝ)^2 * S.card * t^2)) :
    exp (-(Q.t * (S.card * (projected v m/2)^2))) *
      (∫ σ, post β p (amplitude v σ) (along v.val (fun _ => h • (north N).val))
        S (projected v m) t ∂Ghost.law N β p h) ≤
      exp (-badRate * k) + exp (Q.cost * k) * loss (Ghost.law N β p h) m Q.δ := by
  rw [integral_post]
  refine (mul_le_mul_of_nonneg_left (score_estimate hu hG Q.δ) (Real.exp_pos _).le).trans ?_
  rw [mul_add, ← mul_assoc _ (exp (2 * |t| * S.card)), ← Real.exp_add, ← Real.exp_add,
    ← sq_abs t, ht]
  exact add_le_add (Real.exp_le_exp.mpr (Q.main_le hm hv hl))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Q.error_le hr _)) measureReal_nonneg)

theorem price_le (hm : 0 < m) (hu : projected v m ∈ Set.Icc (0:ℝ) 1)
    (hv : m/2 ≤ projected v m)
    (hl : k * Q.r^3 ≤ S.card) (hr : S.card ≤ k * (2*Q.r+1)^3)
    (hG : ∀ t : ℝ, (∫ σ, score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ))
      ∂Ghost.law N β p h) ≤ exp (B * (Q.r:ℝ)^2 * S.card * t^2)) :
    (∫ σ, price β p (amplitude v σ) (along v.val (fun _ => h • (north N).val))
      S (projected v m) Q.t ∂Ghost.law N β p h) ≤
      2 * (exp (-badRate * k) + exp (Q.cost * k) * loss (Ghost.law N β p h) m Q.δ) := by
  have hi (t : ℝ) : Integrable (fun σ => post β p (amplitude v σ)
      (along v.val (fun _ => h • (north N).val)) S (projected v m) t) (Ghost.law N β p h) :=
    ((continuous_post ..).comp (continuous_pi (continuous_amplitude v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ht := abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 4) Q.tilt)
  unfold price
  rw [integral_const_mul,integral_add (hi _) (hi _),mul_add,two_mul]
  exact add_le_add (Q.one_side hm hu hv hl hr ht (hG _))
    (Q.one_side hm hu hv hl hr ((abs_neg _).trans ht) (hG _))

end Plan

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
