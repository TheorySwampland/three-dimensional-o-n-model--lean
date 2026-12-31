module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick.Disk
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! A boundary Julia inequality at two real points. The imaginary
part of the function can vanish throughout the open half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick

open Filter Metric Complex
open scoped Topology ComplexConjugate

variable {x y z w : ℂ} {F : ℂ → ℂ}
variable {A B : ℂ}

private theorem approach (x : ℂ) :
    Tendsto (fun t : ℝ => x + t * I) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t * I) := by fun_prop
  simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ)) |>.tendsto

theorem closed (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) (hx : 0 < x.im) (hy : 0 < y.im) :
    ‖F y - F x‖^2 * (x.im*y.im) ≤ ‖y-x‖^2 * ((F x).im*(F y).im) := by
  have h := (((Complex.continuous_im.tendsto _).comp (approach (F x))).mul
    ((Complex.continuous_im.tendsto _).comp (approach (F y)))).const_mul (‖y-x‖^2)
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hh := interior (F := fun z => F z + t * I)
    (fun z hz => (hd z hz).add_const _) (fun z hz => by
      simpa using add_pos_of_nonneg_of_pos (hp z hz) ht') hx hy
  rwa [add_sub_add_right_eq_sub] at hh

theorem normal (ha : HasDerivAt F A x) (hx : (F x).im = 0) :
    Tendsto (fun t : ℝ => (F (x + t * I)).im / t) (𝓝[>] 0) (𝓝 A.re) := by
  have hh : Tendsto (fun t : ℝ => (t:ℂ) * I) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using approach 0,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne') Complex.I_ne_zero
  refine ((Complex.continuous_re.tendsto _).comp (ha.tendsto_slope_zero.comp hh)).congr
    fun t => ?_
  simp [smul_eq_mul,← Complex.ofReal_inv,hx,div_eq_mul_inv,mul_comm]

theorem julia (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im)
    (ha : HasDerivAt F A 0) (hb : HasDerivAt F B 1)
    (h₀ : (F 0).im = 0) (h₁ : (F 1).im = 0) :
    ‖F 1 - F 0‖^2 ≤ A.re * B.re := by
  have h := ((hb.continuousAt.tendsto.comp (approach 1)).sub
    (ha.continuousAt.tendsto.comp (approach 0))).norm.pow 2
  refine le_of_tendsto_of_tendsto h ((normal ha h₀).mul (normal hb h₁)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hc := closed hd hp (x := 0+t*I) (y := 1+t*I) (by simpa) (by simpa)
  rw [add_sub_add_right_eq_sub,sub_zero,norm_one,one_pow,one_mul] at hc
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos ht' ht')]
  simpa using hc

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick
end
