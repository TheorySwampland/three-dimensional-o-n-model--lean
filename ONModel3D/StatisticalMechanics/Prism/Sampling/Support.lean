module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Contour
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Decay
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Vanishing against tests supported to the right of the exponential
type, ising-ii/prism/sampling.md, lines 84–95, and layer.md, line 109.
Move the vertical contour towards negative real parts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex Filter
open scoped Topology ContDiff

theorem integral_zero_of_type {C R a : ℝ} (hC : 0 ≤ C) (_hR : 0 ≤ R) (ha : R < a)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖f z‖ ≤ C * Real.exp (R * |z.im|))
    {g : ℝ → ℂ} (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hg : tsupport g ⊆ Set.Ici a) :
    (∫ x : ℝ, f x * fourier g x) = 0 := by
  let F (z : ℂ) := f (z * I) * laplace g z
  have hd : Differentiable ℂ F :=
    (hf.comp (differentiable_id.mul_const I)).mul (differentiable_laplace_compact hc.continuous hs)
  have hK : 0 ≤ C * decayConstant g := mul_nonneg hC (decayConstant_nonneg g)
  have hline (x : ℝ) (hx : x ≤ 0) (y : ℝ) :
      ‖F (x + y * I)‖ ≤ C * decayConstant g * Real.exp (x * (a - R)) / (1 + y^2) := by
    let z : ℂ := x + y * I
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    have hl := norm_laplace_le_of_tsupport hc hs z (x * a) (fun t ht => by
      rw [hre]
      exact mul_le_mul_of_nonpos_left (hg ht) hx)
    have hu := hb (z * I)
    rw [mul_I_im, hre, abs_of_nonpos hx] at hu
    rw [him] at hl
    change ‖f (z * I) * laplace g z‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul hu hl (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
    rw [← mul_div_assoc, mul_mul_mul_comm, ← Real.exp_add,
      show R * -x + x * a = x * (a - R) by ring]
  have hshift (x : ℝ) (hx : x ≤ 0) :
      (∫ y : ℝ, F (0 + y * I)) = ∫ y : ℝ, F (x + y * I) := by
    simp only [zero_add]
    have he := vertical_shift (a := 0) (b := x) (f := F) (C := C * decayConstant g)
      (fun z _ => hd z) (fun u hu y => by
        have hu' : u ≤ 0 := (Set.uIcc_of_ge hx ▸ hu : u ∈ Set.Icc x 0).2
        refine (hline u hu' y).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hu' (sub_nonneg.mpr ha.le))))
    simpa only [Complex.ofReal_zero, zero_add] using he
  have hv : Tendsto (fun x : ℝ => C * decayConstant g * Real.exp (x * (a - R)) * Real.pi)
      atBot (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr ha))
    simpa only [Function.comp_apply, id_eq, mul_zero, zero_mul] using
      (ht.const_mul (C * decayConstant g)).mul_const Real.pi
  have hz : (∫ y : ℝ, F (0 + y * I)) = 0 := by
    apply norm_le_zero_iff.mp
    refine ge_of_tendsto hv ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [hshift x hx]
    exact norm_integral_vertical_le (a := x) (b := x) (f := F)
      (fun u hu => by
        have he : u = x := by simpa using hu
        subst u
        exact hline x hx) Set.left_mem_uIcc
  rw [← integral_neg_eq_self (fun x : ℝ => f x * fourier g x) volume]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) hz
  simp only [F, zero_add, mul_assoc (y : ℂ) I I, I_mul_I, mul_neg_one, ofReal_neg,
    fourier, neg_mul, neg_neg, laplace]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
