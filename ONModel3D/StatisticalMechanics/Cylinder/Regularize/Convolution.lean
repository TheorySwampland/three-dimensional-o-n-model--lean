module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Trace
public import Mathlib.MeasureTheory.Integral.Prod

/-! Right Haar invariance transfers the kernel insertion to the
second factor, where only its modulus of continuity matters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Restriction Model
open Character (haar)
open scoped ComplexConjugate

variable {N d : ℕ+} {R : Action N d} {f : H N → ℂ}

theorem K_average (hR : IsType R) (g : GroupO N) (n : ℕ) (hf : Continuous f) :
    K R g (Smoothing.average (Smoothing.kernel N n) R) f =
      ∫ u : H N, (Smoothing.kernel N n u : ℂ) *
        K R g 1 (fun h => f (h * u⁻¹)) ∂haar (H N) := by
  let Φ (h u : H N) := (Smoothing.kernel N n u : ℂ) * test R g (h*u) * f h
  have hΦ : Continuous (Function.uncurry Φ) :=
    ((Complex.continuous_ofReal.comp ((Smoothing.continuous_kernel N n).comp continuous_snd)).mul
      ((continuous_test hR g).comp (continuous_fst.mul continuous_snd))).mul (hf.comp continuous_fst)
  have hi : Integrable (Function.uncurry Φ) ((haar (H N)).prod (haar (H N))) :=
    hΦ.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [K]
  simp_rw [test_average hR g n, ← integral_mul_const]
  refine (integral_integral_swap hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [K_one, ← integral_mul_right_eq_self (fun h : H N => test R g h * f (h * u⁻¹)) u,
    ← integral_const_mul]
  simp only [Φ, mul_inv_cancel, mul_one, mul_assoc]

theorem K_sub (hR : IsType R) (g : GroupO N) {f' : H N → ℂ}
    (hf : Continuous f) (hf' : Continuous f') :
    K R g 1 f - K R g 1 f' = K R g 1 (fun h => f h - f' h) := by
  simp only [K_one, mul_sub]
  exact (integral_sub
    (((continuous_test hR g).mul hf).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_test hR g).mul hf').integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem difference (hR : IsType R) (g : GroupO N) (n : ℕ) (hf : Continuous f) :
    K R g 1 f - K R g (Smoothing.average (Smoothing.kernel N n) R) f =
      ∫ u : H N, (Smoothing.kernel N n u : ℂ) *
        K R g 1 (fun h => f h - f (h * u⁻¹)) ∂haar (H N) := by
  let κ (u : H N) : ℂ := Smoothing.kernel N n u
  have hk : Continuous κ := Complex.continuous_ofReal.comp (Smoothing.continuous_kernel N n)
  have hc : Continuous fun u : H N => K R g 1 (fun h => f (h*u⁻¹)) :=
    continuous_joint hR _ continuous_const
      (hf.comp (continuous_snd.mul continuous_fst.inv))
  have he : K R g 1 f = ∫ u : H N, κ u * K R g 1 f ∂haar (H N) := by
    rw [integral_mul_const, show (∫ u, κ u ∂haar (H N)) = 1 from by
      unfold κ; rw [integral_complex_ofReal, Smoothing.kernel_mass, Complex.ofReal_one], one_mul]
  rw [K_average hR g n hf, he]
  refine (integral_sub (μ := haar (H N)) (f := fun u => κ u * K R g 1 f)
    (g := fun u => κ u * K R g 1 (fun h => f (h*u⁻¹)))
    ((hk.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hk.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [κ]
  rw [← mul_sub, K_sub hR g hf (f' := fun h => f (h * u⁻¹))
    (hf.comp (continuous_id.mul continuous_const))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
