module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Moment
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Joint use of the two directional scores. The exponential moment is at
most one after averaging, without any independence of the scores themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

open Five.Change (Moment)
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

variable [DecidableEq ι] {a : Fin m → Ω → State ι → State ι}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem pair_moment {F G : Ω → ℝ}
    (hF : Moment μ F 0) (hG : Moment μ G 0) :
    Moment μ (fun z => (F z + G z)/2) 0 := by
  have h (x : Ω) : Real.exp ((F x + G x)/2) ≤ (Real.exp (F x) + Real.exp (G x))/2 := by
    have he := convexOn_exp.2 (Set.mem_univ (F x)) (Set.mem_univ (G x))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,show 1/2 * F x + 1/2 * G x = (F x + G x)/2 by ring] at he
    exact he.trans_eq (by ring)
  have hi := (hF.integrable.add hG.integrable).div_const 2
  have ht : Integrable (fun z => Real.exp ((F z + G z)/2)) μ :=
    hi.mono' (((hF.measurable.add hG.measurable).div_const 2).exp.aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h z)
  refine Moment.of_integral ht ((integral_mono ht hi h).trans ?_)
  erw [integral_div,integral_add hF.integrable hG.integrable]
  linarith only [hF.integral_le,hG.integral_le]

theorem joint_moment {c : Fin m → Ω → State ι → State ι}
    (hΔ : 0 < Δ) (ha : ∀ j, Measurable (Function.uncurry (a j)))
    (hc : ∀ j, Measurable (Function.uncurry (c j))) (S : Finset (Fin m)) :
    Moment (μ.prod (law m ι Δ)) (fun z =>
      ((∑ j ∈ S, score Δ (a j z.1 (X z.2 j.val)) (z.2 j)) +
        ∑ j ∈ S, score Δ (c j z.1 (X z.2 (j.val+1))) (residual z.2 j))/2) 0 :=
  pair_moment _ (forward_moment μ hΔ ha S) (backward_moment μ hΔ hc S)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
