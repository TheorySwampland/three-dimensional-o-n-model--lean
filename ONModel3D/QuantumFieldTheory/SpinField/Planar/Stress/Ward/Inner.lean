module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pole
public import StressTensor.Charge.Shape
public import StressTensor.Charge.Polar

/-! The three-point profile at one fixed magnetic spectator measures the
dilation charge. The integration uses the physical Euclidean surface area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux.Pole

open QFTInfra.CFT
open StressTensor.Charge (Window shell e profile profile_measurable profile_continuousAt
  compact_integral_limit polar)
local notation "physicalRadius" => QFTModel.Ising3D.QuantumFieldTheory.radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {χ : ℝ → ℝ} {f F : Point 2 → ℝ} {j : ℕ}

private theorem profile_off {u : Point 2} (hu : shell χ u = 0) (Δ t : ℝ) :
    profile Δ χ t u 0 0 = 0 := by
  unfold profile
  split
  · simp [hu, QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.contract]
  by_cases h : u = 0
  · simp [h, QFTModel.Ising3D.QuantumFieldTheory.radius]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change u i ≠ 0 at hi
  have hc := congrArg (fun M : Tensor => M i i) hu
  simp only [shell, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
    at hc
  rw [eq_zero_of_ne_zero_of_mul_right_eq_zero (mul_ne_zero hi hi) hc, zero_div, mul_zero]

private theorem fixed_profile (w : Window Δ χ f F) :
    Tendsto (fun t => ∫ u, profile Δ χ t u 0 0) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 / 3) * -(4 * Real.pi))) := by
  have hm (t : ℝ) : AEStronglyMeasurable (fun u => profile Δ χ t u 0 0) volume :=
    ((profile_measurable Δ w.smooth t).comp (show Measurable
      (fun u : Point 2 => (u, (0 : Point 2), (0 : Point 2))) by fun_prop)).aestronglyMeasurable
  have hc (u : Point 2) (hu : u ∈ tsupport (shell χ)) :
      ContinuousAt (fun p : ℝ × Point 2 => profile Δ χ p.1 p.2 0 0) (0, u) :=
    (profile_continuousAt Δ w.smooth u 0 0 (w.shell_ne hu)).comp
      (f := fun p : ℝ × Point 2 => (p.1,p.2,0,0)) (x := (0,u)) (by fun_prop)
  have h := (compact_integral_limit w.shell_compact.isCompact _ (fun t _ hu =>
    profile_off (image_eq_zero_of_notMem_tsupport hu) Δ t) hm hc).2
  have he : (∫ u, profile Δ χ 0 u 0 0) = (2 / 3) * -(4 * Real.pi) := by
    simp only [profile, lt_self_iff_false, ite_false]
    rw [integral_const_mul, polar w.smooth w.inner w.outer]
  rwa [he] at h

private theorem inner_profile (hg : G.IsConservedTraceless) (ht : HasStressThreePoint G Δ)
    (w : Window Δ χ f F) (p q : Fin 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), reading G (colors p q) centers χ t =
      coefficient Δ p q * ∫ u, profile Δ χ t u 0 0 := by
  filter_upwards [self_mem_nhdsWithin, inner_separated w] with t hp hd
  change 0 < t at hp
  rw [reading, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : u ∈ tsupport (shell χ)
  · rw [shell_pair hg ht p q (hd u hu), profile, ite_eq_left hp]
    simp only [smul_zero, add_zero, sub_zero]
    have he : physicalRadius (0-e) = 1 := by
      rw [zero_sub]
      exact (Geometry.radius_neg e).trans unit_radius
    rw [he, Real.one_rpow]
    change _ = coefficient Δ p q * (t^3 *
      (1 / (radius (t • u) ^ 3 * radius (t • u - e) ^ 3)) *
      (∑ a, ∑ b, shell χ u a b * threePointPolarization (t • u) 0 e a b))
    ring
  have hz := image_eq_zero_of_notMem_tsupport hu
  simp [hz, profile_off hz]

/-- The normalization of a single centered dilation follows from the
three-point function with one external magnetic point. -/
theorem dilation_pole (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (h : Apart j centers) (p q : Fin 2) : dilation G (colors p q) 0 j centers = if p = q then Δ else 0 := by
  obtain ⟨χ, f, F, w⟩ := StressTensor.Charge.exists_window Δ
  let c := coefficient Δ p q
  have he : (fun _ => dilation G (colors p q) 0 j centers) =ᶠ[𝓝[>] 0]
      fun t => c * ∫ u, profile Δ χ t u 0 0 := by
    filter_upwards [inner_reading hg h w p q, inner_profile hg.stress ht w p q] with t h₁ h₂
    exact h₁.symm.trans h₂
  have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' he)
    ((fixed_profile w).const_mul c)
  rw [heq]
  unfold c coefficient
  split
  · field_simp
    ring
  simp

end WardFlux.Pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
