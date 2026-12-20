module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Critical.InverseSquare
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Separate continuity of the Newton pairing. Near the diagonal the
inverse square on a unit ball is integrable. Elsewhere a fourth-order
Schwartz seminorm controls the varying test locally uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest testSize continuous_testSize inverseSquare inverseSquare_nonneg
  integrableOn_inverseSquare)
open scoped Topology

private theorem exists_newton_majorant :
    ∃ D : Point 2 → ℝ, Integrable D ∧ (∀ x, 0 ≤ D x) ∧
      ∀ x, (Real.sqrt (∑ i, (x i)^2))⁻¹ ≤ 1 + D x := by
  let D := (Metric.closedBall (0 : Point 2) 1).indicator inverseSquare
  have hn (x : Point 2) : 0 ≤ D x := Set.indicator_nonneg (fun y _ => inverseSquare_nonneg y) x
  refine ⟨D, (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_inverseSquare 1), hn, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    simpa using add_nonneg zero_le_one (hn 0)
  have h : ‖x‖ ≤ Real.sqrt (∑ i, (x i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine (inv_anti₀ (norm_pos_iff.mpr hx) h).trans ?_
  by_cases hb : x ∈ Metric.closedBall (0 : Point 2) 1
  · unfold D
    rw [Set.indicator_of_mem hb, inverseSquare, ← inv_pow]
    nlinarith only [sq_nonneg (‖x‖⁻¹ - 1), inv_nonneg.mpr (norm_nonneg x)]
  · have h1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hb
    exact (inv_le_one_of_one_le₀ h1.le).trans (le_add_of_nonneg_right (hn x))

private theorem newton_test_bound {f : RealTest} {M : ℝ} (h : 2^4 * testSize f ≤ M)
    (x : Point 2) : ‖f x‖ ≤ ((1 + ‖x‖)^4)⁻¹ * M ∧ ‖f x‖ ≤ M := by
  have hs : (1 + ‖x‖)^4 * ‖f x‖ ≤ 2^4 * testSize f := by
    simpa [testSize] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f x
  refine ⟨(le_inv_mul_iff₀ (by positivity)).mpr (hs.trans h), ?_⟩
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (hs.trans h)

theorem continuous_newtonPair_left (g : RealTest) : Continuous fun f => newtonPair f g := by
  obtain ⟨D, hD, hn, hd⟩ := exists_newton_majorant
  have hw : Integrable (fun x : Point 2 => ((1 + ‖x‖)^4)⁻¹) := by
    have h : (Module.finrank ℝ (Point 2) : ℝ) < 4 := by simp [Point]; norm_num
    have he (x : Point 2) : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖)^4)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    simpa only [he] using (integrable_one_add_norm (μ := volume) h)
  rw [continuous_iff_continuousAt]
  intro f₀
  let M := 2^4 * testSize f₀ + 1
  have hm : ∀ᶠ f in 𝓝 f₀, 2^4 * testSize f ≤ M :=
    ((continuous_const.mul continuous_testSize).continuousAt.eventually
      (gt_mem_nhds (show 2^4 * testSize f₀ < M from lt_add_one _))).mono fun _ h => le_of_lt h
  have hg : Integrable (fun y => ‖g y‖) := g.integrable.norm
  have hi : Integrable (fun p : Point 2 × Point 2 => M * (D (p.1 - p.2) * ‖g p.2‖)) :=
    ((measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (hD.mul_prod hg)).const_mul M
  unfold newtonPair
  refine continuousAt_of_dominated (.of_forall fun f => (integrable_newton_pair f g).1)
    ?_ ((((hw.mul_const M).mul_prod hg).add hi).div_const (4 * Real.pi)) ?_
  · filter_upwards [hm] with f hf
    filter_upwards with p
    obtain ⟨h₁, h₂⟩ := newton_test_bound hf p.1
    have hc : 0 ≤ 4 * Real.pi := by positivity
    rw [norm_div, norm_mul, Real.norm_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)),
      div_mul_eq_div_div_swap]
    refine div_le_div_of_nonneg_right ?_ hc
    rw [div_eq_mul_inv]
    calc
      _ ≤ ‖f p.1‖ * ‖g p.2‖ * (1 + D (p.1 - p.2)) :=
        mul_le_mul_of_nonneg_left (hd _) (by positivity)
      _ = ‖f p.1‖ * ‖g p.2‖ + ‖f p.1‖ * (D (p.1 - p.2) * ‖g p.2‖) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (hn _) (norm_nonneg _)))
  · filter_upwards with p
    have hc : Continuous (fun f : RealTest => f p.1) :=
      ((BoundedContinuousFunction.evalCLM ℝ p.1).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ ℝ)).continuous
    exact ((hc.mul continuous_const).div_const _).continuousAt

theorem continuous_newtonPair_right (f : RealTest) : Continuous fun g => newtonPair f g := by
  simpa only [newtonPair_symm f] using continuous_newtonPair_left f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
