module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Fourier

/-! Fourier coefficients determine an integrable function at its interior
points of continuity. A real positive definite kernel has a symbol with
nonnegative real part at every such point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {d : ℕ} {G : (Fin d → ℝ) → ℂ}

theorem integrable_wave (hG : IntegrableOn G (cube d)) (x : Fin d → ℤ) :
    IntegrableOn (fun k => wave x k * G k) (cube d) :=
  Integrable.bdd_mul hG (continuous_wave x).aestronglyMeasurable
    (.of_forall fun k => (norm_wave x k).le)

/-- The quadratic form of a trigonometric polynomial in Fourier coefficients. -/
theorem integral_form (hG : IntegrableOn G (cube d)) (g : AddMonoidAlgebra ℂ (Fin d → ℤ)) :
    (∫ k in cube d, eval k g * conj (eval k g) * G k) =
      ∑ x ∈ g.coeff.support, ∑ y ∈ g.coeff.support, g.coeff x * conj (g.coeff y) *
        ∫ k in cube d, wave (x - y) k * G k := by
  have he (k : Fin d → ℝ) : eval k g * conj (eval k g) * G k =
      ∑ x ∈ g.coeff.support, ∑ y ∈ g.coeff.support, g.coeff x * conj (g.coeff y) *
        (wave (x - y) k * G k) := by
    rw [eval_apply,map_sum,Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul,conj_wave,sub_eq_add_neg,wave_add]
    ring
  simp only [he]
  have hi (x y : Fin d → ℤ) := (integrable_wave hG (x - y)).const_mul
    (g.coeff x * conj (g.coeff y))
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]

theorem integral_bell (p : Fin d → ℝ) (n : ℕ) (hG : IntegrableOn G (cube d)) :
    (∫ k in cube d, bell p k ^ n • G k) =
      ∑ x ∈ (peak p ^ n).coeff.support, ∑ y ∈ (peak p ^ n).coeff.support,
        (peak p ^ n).coeff x * conj ((peak p ^ n).coeff y) *
          ∫ k in cube d, wave (x - y) k * G k := by
  rw [← integral_form hG]
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only
  rw [map_pow,map_pow,← mul_pow,eval_peak,Complex.real_smul,Complex.ofReal_pow]

/-- A vanishing Fourier transform forces zero at interior points of continuity. -/
theorem eq_zero_of_integral (hG : IntegrableOn G (cube d))
    (hz : ∀ x : Fin d → ℤ, (∫ k in cube d, wave x k * G k) = 0)
    {p : Fin d → ℝ} (hp : p ∈ interior (cube d)) (hc : ContinuousAt G p) : G p = 0 := by
  refine tendsto_nhds_unique (tendsto_peak hp hG hc) ?_
  simp only [integral_bell p _ hG,hz,mul_zero,Finset.sum_const_zero,smul_zero]
  exact tendsto_const_nhds

/-- The symbol of a positive definite real kernel is nonnegative at a point. -/
theorem symbol_nonneg (hG : IntegrableOn G (cube d)) (K : (Fin d → ℤ) → ℝ)
    (hK : ∀ x : Fin d → ℤ, (∫ k in cube d, wave x k * G k) = (2 * (Real.pi : ℂ)) ^ d * K x)
    (hpos : ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * K (x - y))
    {p : Fin d → ℝ} (hp : p ∈ interior (cube d)) (hc : ContinuousAt G p) : 0 ≤ (G p).re := by
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_peak hp hG hc)) (.of_forall fun n => ?_)
  rw [Function.comp_apply,Complex.smul_re,smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (integral_nonneg fun k => pow_nonneg (bell_nonneg p k) n)) ?_
  rw [integral_bell p n hG]
  set g := peak p ^ n
  have hr := add_nonneg (hpos g.coeff.support fun x => (g.coeff x).re)
    (hpos g.coeff.support fun x => (g.coeff x).im)
  have he : (∑ x ∈ g.coeff.support, ∑ y ∈ g.coeff.support,
      g.coeff x * conj (g.coeff y) * ∫ k in cube d, wave (x - y) k * G k).re =
      (2 * Real.pi) ^ d * ((∑ x ∈ g.coeff.support, ∑ y ∈ g.coeff.support,
        (g.coeff x).re * (g.coeff y).re * K (x - y)) +
          ∑ x ∈ g.coeff.support, ∑ y ∈ g.coeff.support,
            (g.coeff x).im * (g.coeff y).im * K (x - y)) := by
    rw [Complex.re_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : (2 * (Real.pi : ℂ)) ^ d * K (x - y) = (((2 * Real.pi) ^ d * K (x - y) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hK,hw,Complex.re_mul_ofReal,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  exact mul_nonneg (pow_nonneg Real.two_pi_pos.le d) hr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
