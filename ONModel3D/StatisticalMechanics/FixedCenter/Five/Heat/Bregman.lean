module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Cost
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Jensen deficit of a cost with curvature at most one controls the variance
of its derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Transport

variable {c : ℝ → ℝ} {L : ℝ}

namespace RegularCost

/-- Subtracting half the squared slope change leaves a function minimized at `b`. -/
theorem bregman (h : RegularCost c L) (a b : ℝ) :
    (deriv c a - deriv c b)^2 / 2 ≤ c a - c b - deriv c b * (a - b) := by
  let F : ℝ → ℝ := fun x => c x - c b - deriv c b * (x - b) -
    (deriv c x - deriv c b)^2 / 2
  let G : ℝ → ℝ := fun x => (deriv c x - deriv c b) * (1 - deriv (deriv c) x)
  have hd (x) : HasDerivAt F (G x) x := by
    have h1 := ((h.hasDerivAt x).sub_const (c b)).sub
      (((hasDerivAt_id' x).sub_const b).const_mul (deriv c b))
    have h2 := (((h.hasDerivAt_deriv x).sub_const (deriv c b)).pow 2).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    simp only [G, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hmin : F b ≤ F a := by
    rcases le_total b a with ha|ha
    · have hm : MonotoneOn F (Ici b) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) fun x hx =>
            mul_nonneg (sub_nonneg.mpr (h.strictMono_deriv.monotone (interior_subset hx)))
              (sub_nonneg.mpr (h.curvature x))
      exact hm self_mem_Ici ha ha
    · have hm : AntitoneOn F (Iic b) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic b) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) fun x hx =>
            mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (h.strictMono_deriv.monotone (interior_subset hx)))
              (sub_nonneg.mpr (h.curvature x))
      exact hm ha self_mem_Iic ha
  have h0 : F b = 0 := by simp [F]
  exact sub_nonneg.mp (h0.ge.trans hmin)

theorem deriv_sq_le (h : RegularCost c L) (a : ℝ) : deriv c a ^ 2 ≤ 2 * c a := by
  have hb := h.bregman a 0
  rw [h.zero, h.stationary, sub_zero, sub_zero, zero_mul, sub_zero] at hb
  linarith

theorem nonneg (h : RegularCost c L) (a : ℝ) : 0 ≤ c a := by
  linarith [h.deriv_sq_le a, sq_nonneg (deriv c a)]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrable (h : RegularCost c L) (hf : Integrable f μ) :
    Integrable (fun ω => c (f ω)) μ := by
  refine (hf.norm.const_mul (L.toNNReal : ℝ)).mono'
    (h.contDiff.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  simpa only [h.zero, sub_zero] using h.lipschitz.norm_sub_le (f ω) 0

theorem integrable_deriv (h : RegularCost c L) (hf : Integrable f μ) :
    Integrable (fun ω => deriv c (f ω)) μ :=
  (integrable_const L).mono'
    (h.continuous_deriv.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun _ => h.bound _)

theorem integrable_sq_sub (h : RegularCost c L) (hf : Integrable f μ) (a : ℝ) :
    Integrable (fun ω => (deriv c (f ω) - a)^2) μ := by
  have hi := (h.integrable_deriv hf).sub (integrable_const a)
  simp only [sq]
  exact hi.mul_bdd (c := L + |a|) hi.aestronglyMeasurable (ae_of_all _ fun ω =>
    (norm_sub_le _ _).trans (add_le_add_left (h.bound _) _))

theorem variance_le (h : RegularCost c L) (hf : Integrable f μ) :
    (∫ ω, (deriv c (f ω) - ∫ u, deriv c (f u) ∂μ)^2 ∂μ) / 2 ≤
      (∫ ω, c (f ω) ∂μ) - c (∫ ω, f ω ∂μ) := by
  let b := ∫ ω, f ω ∂μ
  let e := ∫ ω, deriv c (f ω) ∂μ
  let p := deriv c b
  have hi := h.integrable hf
  have hy := h.integrable_deriv hf
  have h1 := hi.sub (integrable_const (c b))
  have h2 := (hf.sub (integrable_const b)).const_mul p
  have h3 := (hy.sub (integrable_const e)).const_mul (p - e)
  have hmain :
      (∫ ω, (deriv c (f ω) - e)^2 / 2 ∂μ) ≤
        ∫ ω, c (f ω) - c b - p * (f ω - b) + (p - e) * (deriv c (f ω) - e) ∂μ := by
    refine integral_mono ((h.integrable_sq_sub hf e).div_const 2) ((h1.sub h2).add h3) fun ω => ?_
    change _ ≤ c (f ω) - c b - deriv c b * (f ω - b) +
      (deriv c b - e) * (deriv c (f ω) - e)
    nlinarith only [h.bregman (f ω) b, sq_nonneg (deriv c b - e)]
  erw [integral_div, integral_add (h1.sub h2) h3, integral_sub h1 h2,
    integral_sub hi (integrable_const _), integral_const_mul, integral_const_mul,
    integral_sub hf (integrable_const _), integral_sub hy (integrable_const _)] at hmain
  simpa only [b, e, integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero,
    add_zero] using hmain


variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}

theorem table_variance_le (h : RegularCost c L) (hX : Integrable X μ) :
    (∫ ω, ∑ i, (deriv c (X ω i) - ∫ u, deriv c (X u i) ∂μ)^2 ∂μ) / 2 ≤
      (∫ ω, tableCost c (X ω) ∂μ) - tableCost c (∫ ω, X ω ∂μ) := by
  unfold tableCost
  rw [integral_finsetSum _ (fun i _ => h.integrable_sq_sub (hX.eval i) _),
    integral_finsetSum _ (fun i _ => h.integrable (hX.eval i)),
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eval_integral (fun j => hX.eval j)]
  exact h.variance_le (hX.eval i)

theorem speed_sq_le (h : RegularCost c L) (u : (ι → ℝ) × (ι → ℝ)) :
    ∑ i, (speed c u i)^2 ≤ 2 * cost c u := by
  rw [cost, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => h.deriv_sq_le _

end RegularCost

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
