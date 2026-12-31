module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin.Ratio
import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The normalized one-site partition function converges to the
two-sign partition function uniformly on every bounded real interval.
No lower bound on the magnitude of the incident field is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin

open Filter MeasureTheory
open Auxiliary (pin z)
open scoped Topology

variable {N : ℕ+} {u x B : ℝ}

private theorem loss (hu : |u| ≤ B) (hx : |x| ≤ 1) :
    |Real.cosh u - Real.cosh (u*x)| ≤ Real.sinh B * B * (1 - |x|) := by
  have h := mul_le_of_le_one_right (abs_nonneg u) hx
  have hs := (convex_Icc (0:ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cosh) (f' := Real.sinh) (C := Real.sinh B)
    (fun t _ => (Real.hasDerivAt_cosh t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs,Real.abs_sinh,abs_of_nonneg ht.1]
      exact Real.sinh_le_sinh.mpr ht.2)
    (show |u| * |x| ∈ Set.Icc (0:ℝ) B from ⟨by positivity,h.trans hu⟩)
    (show |u| ∈ Set.Icc (0:ℝ) B from ⟨abs_nonneg _,hu⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),
    ← abs_mul,Real.cosh_abs,Real.cosh_abs] at hs
  rw [abs_mul,show |u| - |u| * |x| = |u| * (1 - |x|) by ring,
    ← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Real.sinh_nonneg_iff.mpr ((abs_nonneg _).trans hu)))
    (sub_nonneg.mpr hx))

private theorem loss_limit (a : Fin N) :
    Tendsto (fun R : ℝ => ∫ s : Spin N, 1 - |s.val a| ∂(sphereLaw N).tilted (pin a R))
      atTop (𝓝 0) := by
  let x : Spin N := ⟨EuclideanSpace.single a 1, by simp⟩
  let F := fun s : Spin N => (s.val a)^2 - 1
  have hx : F x = 0 := by simp [F,x]
  have hf : Continuous F := ((spinCoordinate N a).continuous.pow 2).sub continuous_const
  have hg : Continuous (fun s : Spin N => 1 - |s.val a|) :=
    continuous_const.sub (spinCoordinate N a).continuous.abs
  have hmax (s : Spin N) : F s ≤ F x := by
    rw [hx]
    simpa only [F,sub_nonpos,sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (coord_le a s) 2
  have hz (s : Spin N) (h : F s = F x) : 1 - |s.val a| = 0 := by
    rw [hx] at h
    change (s.val a)^2 - 1 = 0 at h
    nlinarith [abs_nonneg (s.val a),sq_abs (s.val a)]
  refine (FixedCenter.tendsto_tilted_of_max (sphereLaw N) hf hg hmax hz).congr fun R => ?_
  rw [funext (pin_eq a R)]

theorem uniform (a : Fin N) (B : ℝ) :
    TendstoUniformlyOn (fun R : ℝ => fun u => z a R u / z a R 0)
      Real.cosh atTop (Set.Icc (-B) B) := by
  have ht := (loss_limit a).const_mul (Real.sinh B * B)
  rw [mul_zero] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with R hR u hu
  let μ := (sphereLaw N).tilted (pin a R)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted
    ((continuous_pin a R).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi : Integrable (fun s : Spin N => Real.cosh (u * s.val a)) μ :=
    (Real.continuous_cosh.comp ((spinCoordinate N a).continuous.const_mul u))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun s : Spin N => 1 - |s.val a|) μ :=
    (continuous_const.sub (spinCoordinate N a).continuous.abs)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Real.dist_eq,ratio_cosh]
  refine lt_of_le_of_lt ?_ hR
  change |Real.cosh u - (∫ s : Spin N, Real.cosh (u * s.val a) ∂μ)| ≤
    Real.sinh B * B * ∫ s : Spin N, 1 - |s.val a| ∂μ
  rw [← show (∫ _ : Spin N, Real.cosh u ∂μ) = Real.cosh u by
    rw [integral_const,probReal_univ,one_smul],← integral_sub (integrable_const _) hi,
    ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((integrable_const _).sub hi).abs (hj.const_mul _)
      fun s => loss (abs_le.mpr hu) (coord_le a s))

theorem tendsto (a : Fin N) (u : ℝ) :
    Tendsto (fun n : ℕ => z a n u / z a n 0) atTop (𝓝 (Real.cosh u)) :=
  ((uniform a |u|).tendsto_at (show u ∈ Set.Icc (-|u|) |u| from
    abs_le.mp le_rfl)).comp tendsto_natCast_atTop_atTop

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin
