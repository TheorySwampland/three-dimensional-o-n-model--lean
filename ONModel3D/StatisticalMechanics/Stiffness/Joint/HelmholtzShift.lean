module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Smooth tests as square integrable functions. The translates of a compactly
supported test tend weakly to zero at infinity, because a square integrable function
is close to a continuous function with compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology ENNReal

/-- Square integrable functions on physical space. -/
abbrev Square : Type := Lp ℝ 2 (volume : Measure (Point 2))

/-- The square integrable function of a smooth test. -/
def square : RealTest →L[ℝ] Square := SchwartzMap.toLpCLM ℝ ℝ 2 volume

theorem square_ae (f : RealTest) : square f =ᵐ[volume] f := f.coeFn_toLp 2 volume

theorem inner_square_square (f g : RealTest) : ⟪square f, square g⟫_ℝ = ∫ y, f y * g y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [square_ae f, square_ae g] with y h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem norm_square_shift (f : RealTest) (x : Point 2) :
    ‖square (f.compSubConstCLM ℝ x)‖ = ‖square f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_square_square,
    inner_square_square]
  exact integral_sub_right_eq_self (fun y => f y * f y) x

/-- Translates of a compactly supported test tend weakly to zero. -/
theorem tendsto_inner_shift (v : Square) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun x => ⟪v, square (f.compSubConstCLM ℝ x)⟫_ℝ) (cocompact (Point 2)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (‖square f‖ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg, hvg, hgc, hgm⟩ := (Lp.memLp v).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ε := ENNReal.ofReal δ) (by simpa using hδ)
  have hn : ‖v - hgm.toLp g‖ ≤ δ := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ((eLpNorm_congr_ae ?_).trans_le hvg)
    filter_upwards [Lp.coeFn_sub v (hgm.toLp g), hgm.coeFn_toLp] with y h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
  have hK : IsCompact ((fun p : Point 2 × Point 2 => p.1 - p.2) '' (tsupport g ×ˢ tsupport (⇑f))) :=
    (hg.isCompact.prod hf.isCompact).image continuous_sub
  filter_upwards [hK.compl_mem_cocompact] with x hx
  have hz : ⟪hgm.toLp g, square (f.compSubConstCLM ℝ x)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgm.coeFn_toLp, square_ae (f.compSubConstCLM ℝ x)] with y h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply, Pi.zero_apply]
    by_contra h
    have hm : g y * f (y - x) ≠ 0 := fun he => h (by simpa [mul_comm] using he)
    exact hx ⟨(y, y - x), ⟨subset_tsupport g (left_ne_zero_of_mul hm),
      subset_tsupport _ (right_ne_zero_of_mul hm)⟩, sub_sub_cancel y x⟩
  have he : ⟪v, square (f.compSubConstCLM ℝ x)⟫_ℝ =
      ⟪v - hgm.toLp g, square (f.compSubConstCLM ℝ x)⟫_ℝ := by rw [inner_sub_left, hz, sub_zero]
  rw [dist_zero_right, he]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [norm_square_shift]
  refine (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
