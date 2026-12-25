module

public import ONModel3D.Definition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi

/-! Exponential vectors in Gaussian space. Their pairings are the exponentials of the
inner products, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {N : ℕ+}

/-- The standard Gaussian law. -/
def noise (N : ℕ+) : Measure (Fin N → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noise N) := by
  unfold noise
  infer_instance

/-- The exponential vector of `z`. -/
def wave (z : SpinSpace N) (g : Fin N → ℝ) : ℝ := ∏ i, Real.exp (z i * g i - z i ^ 2 / 2)

theorem wave_pos (z : SpinSpace N) (g : Fin N → ℝ) : 0 < wave z g :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem continuous_wave : Continuous fun p : SpinSpace N × (Fin N → ℝ) => wave p.1 p.2 := by
  unfold wave
  fun_prop

theorem measurable_wave_comp {A : Type} [MeasurableSpace A] {f : A → SpinSpace N}
    {g : A → Fin N → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => wave (f a) (g a) := by
  have h (i : Fin N) : Measurable fun a => f a i :=
    (EuclideanSpace.proj i : SpinSpace N →L[ℝ] ℝ).continuous.measurable.comp hf
  exact Finset.measurable_prod _ fun i _ => (((h i).mul ((measurable_pi_apply i).comp hg)).sub
    (((h i).pow_const 2).div_const 2)).exp

theorem measurable_wave (z : SpinSpace N) : Measurable (wave z) :=
  measurable_wave_comp measurable_const measurable_id

/-- A bound of all exponential vectors in a ball. -/
def tower (r : ℝ) (g : Fin N → ℝ) : ℝ := ∏ i, Real.exp (r * |g i|)

theorem continuous_tower (r : ℝ) : Continuous (tower (N := N) r) := by
  unfold tower
  fun_prop

theorem wave_le {r : ℝ} {z : SpinSpace N} (hz : ‖z‖ ≤ r) (g : Fin N → ℝ) :
    wave z g ≤ tower r g := by
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => Real.exp_le_exp.mpr ?_
  have h1 : |z i| ≤ r := (PiLp.norm_apply_le z i).trans hz
  have h2 : z i * g i ≤ |z i| * |g i| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (g i))
  nlinarith [sq_nonneg (z i)]

theorem memLp_tower (r : ℝ) : MemLp (tower (N := N) r) 2 (noise N) := by
  rw [memLp_two_iff_integrable_sq (continuous_tower r).aestronglyMeasurable]
  have h : Integrable (fun x : ℝ => Real.exp (2 * r * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x : ℝ => x) (integrable_exp_mul_gaussianReal _)
      (integrable_exp_mul_gaussianReal _)
  refine (Integrable.fintype_prod (f := fun _ : Fin N => fun x : ℝ => Real.exp (2 * r * |x|))
    fun _ => h).congr (.of_forall fun g => ?_)
  simp only [tower, ← Finset.prod_pow, ← Real.exp_natCast_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem integral_wave (z y : SpinSpace N) :
    ∫ g, wave z g * wave y g ∂noise N = Real.exp ⟪z, y⟫_ℝ := by
  have h (i : Fin N) : (∫ x : ℝ, Real.exp (z i * x - z i ^ 2 / 2) * Real.exp (y i * x - y i ^ 2 / 2)
      ∂gaussianReal 0 1) = Real.exp (y i * z i) := by
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (z i + y i)
    simp only [mgf, id_eq, NNReal.coe_one] at hm
    have he (x : ℝ) : Real.exp (z i * x - z i ^ 2 / 2) * Real.exp (y i * x - y i ^ 2 / 2) =
        Real.exp (-(z i ^ 2 + y i ^ 2) / 2) * Real.exp ((z i + y i) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    simp only [he]
    rw [integral_const_mul, hm, ← Real.exp_add]
    ring_nf
  simp only [wave, ← Finset.prod_mul_distrib]
  rw [noise, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x =>
    Real.exp (z i * x - z i ^ 2 / 2) * Real.exp (y i * x - y i ^ 2 / 2))]
  simp only [h, ← Real.exp_sum]
  rfl

theorem integrable_wave (z y : SpinSpace N) :
    Integrable (fun g => wave z g * wave y g) (noise N) :=
  Integrable.of_integral_ne_zero (by rw [integral_wave]; exact (Real.exp_pos _).ne')

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
