module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Occupation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The uniform degree estimate and its integrated version for one enlarged
vertex, corresponding to disorder/charge.md (6) and (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Bridge.Sector

namespace Degree

/-- A uniform allowance for the first moment at a marked vertex. -/
def allowance (L : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) + 1 + L * (((k : ℝ) + 2) * 3)

theorem allowance_pos {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 < allowance L k := by
  unfold allowance
  positivity

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Bridge.Graph I E) {q : I → ℝ} {x o : I} {L : ℝ}

theorem flow_bound (hq : 0 ≤ q) (h3 : ∀ y, q y ≤ 3) (ho : x ≠ o)
    (hj : (∑ y, g.jump x y) ≤ L) (k : ℕ) :
    q x * flow g x o k q ≤ allowance L k * mass g x o (k+1) q := by
  have hp : ∀ y, response g q y x ≤ 3 := by
    intro y
    have he : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    exact (response_le g q y x).trans ((mul_le_mul (Real.sqrt_le_sqrt (h3 y))
      (Real.sqrt_le_sqrt (h3 x)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq he)
  have hm := mass_nonneg g x o (k+1) q
  rw [flow_eq g hq ho, allowance, add_mul _ (L * _)]
  refine add_le_add le_rfl ?_
  let b := (((k : ℝ) + 2) * 3) * mass g x o (k+1) q
  have hb : 0 ≤ b := by unfold b; positivity
  rw [mul_assoc L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hb)
  rw [Finset.sum_mul, back]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (g.jump_nonneg _ _)
  refine (remove g hq x o y (k+1)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hp y) (by positivity)).trans_eq ?_
  push_cast
  ring

/-- The unnormalized charge grows by at most a bounded factor when the touched
squared radius is enlarged from one to three. -/
theorem enlarge (ho : x ≠ o) (hj : (∑ y, g.jump x y) ≤ L) (hL : 0 ≤ L) (k : ℕ) :
    mass g x o (k+1) (Function.update 1 x 3) ≤
      Real.exp (2 * allowance L k) * mass g x o (k+1) 1 := by
  let K := allowance L k
  let Q := fun t : ℝ => Function.update (1 : I → ℝ) x t
  let M := fun t => mass g x o (k+1) (Q t)
  let F := fun t => M t * Real.exp (-K * t)
  let F' := fun t => (flow g x o k (Q t) - K * M t) * Real.exp (-K * t)
  have hc : Continuous M := (continuous_mass _ _ _ _).comp (continuous_section _ _)
  have hk : 0 ≤ K := (allowance_pos hL k).le
  have ht {t : ℝ} (h : t ∈ interior (Set.Icc (1:ℝ) 3)) : t ∈ Set.Icc (1:ℝ) 3 :=
    interior_subset h
  have hm : AntitoneOn F (Set.Icc (1:ℝ) 3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hc.mul (continuous_const.mul continuous_id).rexp).continuousOn (f' := F') ?_ ?_
    · intro t h
      have hd := mass_derivative g (update_nonneg (q := (1:I → ℝ)) zero_le_one x
        (zero_le_one.trans (ht h).1)) ho k
      simp only [Function.update_self, Function.update_idem] at hd
      have he := hd.mono (show interior (Set.Icc (1:ℝ) 3) ⊆ Set.Ici (0:ℝ) from
        fun _ hs => zero_le_one.trans (ht hs).1)
      refine (he.fun_mul (((hasDerivAt_id' t).const_mul (-K)).exp.hasDerivWithinAt)).congr_deriv ?_
      change flow g x o k (Q t) * Real.exp (-K * t) + M t * _ = _
      unfold F'
      ring
    · intro t h
      have hq : 0 ≤ Q t := update_nonneg zero_le_one _ (zero_le_one.trans (ht h).1)
      have h3 (y) : Q t y ≤ 3 := by
        by_cases e : y = x
        · simpa [Q, e] using (ht h).2
        · simp [Q, e]
      have hd := flow_bound g hq h3 ho hj k
      rw [show Q t x = t from Function.update_self _ _ _] at hd
      have hm := mul_nonneg hk (mass_nonneg g x o (k+1) (Q t))
      refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (Real.exp_pos _).le
      by_cases hn : 0 ≤ flow g x o k (Q t)
      · exact (le_mul_of_one_le_left hn (ht h).1).trans hd
      exact (le_of_not_ge hn).trans hm
  have h := hm (show (1:ℝ) ∈ Set.Icc 1 3 by norm_num)
    (show (3:ℝ) ∈ Set.Icc 1 3 by norm_num) (by norm_num)
  have h1 : Q 1 = 1 := Function.update_eq_self x 1
  unfold F M at h
  rw [h1] at h
  refine le_of_mul_le_mul_right (h.trans_eq ?_) (Real.exp_pos _)
  rw [mul_right_comm, ← Real.exp_add, show 2 * allowance L k + -K * 3 = -K * 1 by
    unfold K; ring, mul_comm]

end Degree

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
