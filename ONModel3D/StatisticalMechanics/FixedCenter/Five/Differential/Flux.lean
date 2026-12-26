module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Box
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed response functions for the forward and reverse endpoint fluxes.
Both have derivative between zero and one, with no evenness assumption on the cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open Set MeasureTheory Heat

/-- A signed velocity as a function of the displacement from an endpoint. -/
structure Response (r R : ℝ → ℝ) (L : ℝ) : Prop where
  deriv : ∀ t, HasDerivAt r (R t) t
  cont : Continuous R
  nonneg : ∀ t, 0 ≤ R t
  le_one : ∀ t, R t ≤ 1
  zero : r 0 = 0
  bound : ∀ t, |r t| ≤ L

variable {r R c : ℝ → ℝ} {L : ℝ}

theorem forward (hc : RegularCost c L) : Response (deriv c) (deriv (deriv c)) L :=
  ⟨hc.hasDerivAt_deriv, hc.continuous_deriv_deriv, fun t => (hc.pos t).le, hc.curvature,
    hc.stationary, hc.bound⟩

theorem reverse (hc : RegularCost c L) :
    Response (fun t => -deriv c (-t)) (fun t => deriv (deriv c) (-t)) L := by
  refine ⟨fun t => ?_, hc.continuous_deriv_deriv.comp continuous_id.neg,
    fun t => (hc.pos _).le, fun t => hc.curvature _, by simp [hc.stationary],
    fun t => by simpa using hc.bound (-t)⟩
  exact ((hc.hasDerivAt_deriv (-t)).comp t (hasDerivAt_id' t).fun_neg).fun_neg.congr_deriv (by ring)

theorem Response.continuous (hr : Response r R L) : Continuous r :=
  continuous_iff_continuousAt.mpr fun t => (hr.deriv t).continuousAt

theorem Response.mono (hr : Response r R L) : Monotone r :=
  monotone_of_hasDerivAt_nonneg hr.deriv hr.nonneg

theorem Response.increment (hr : Response r R L) {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) :
    r (b - y) - r (a - x) ≤ b - a := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hr.deriv t).hasDerivWithinAt) (C := 1)
    (fun t _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hr.nonneg t)]; exact hr.le_one t)
    (mem_univ (a - x)) (mem_univ (b - x))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_sub_cancel_right,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  exact (sub_le_sub (hr.mono (sub_le_sub_left hxy b)) (le_refl (r (a - x)))).trans
    ((le_abs_self _).trans h1)

/-- Multiplication by a smooth density preserves the one-sided increment bound. -/
theorem Response.flux (hr : Response r R L) {a b x y p q P D : ℝ}
    (hab : a ≤ b) (hxy : x ≤ y) (hq : 0 ≤ q) (hP : q ≤ P) (hD : |q - p| ≤ D * (b - a)) :
    q * r (b - y) - p * r (a - x) ≤ (P + D * L) * (b - a) := by
  have h1 := mul_le_mul (hr.increment hab hxy) hP hq (sub_nonneg.mpr hab)
  have h2 : (q - p) * r (a - x) ≤ D * (b - a) * L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hD (hr.bound _) (abs_nonneg _) ((abs_nonneg _).trans hD)
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
