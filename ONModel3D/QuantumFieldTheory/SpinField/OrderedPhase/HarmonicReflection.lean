module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedNull
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMirror
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPole
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! A one-sided Laplacian has zero reflected norm under the Newton
two-point identity. Reflected Cauchy–Schwarz therefore annihilates its
pairing with every monomial on the other side of the coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest HasCubicSymmetry)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {v : SpinSpace N} {R : ℕ → Scale} {n : ℕ}

theorem hasCompactSupport_directionTest (b : SpinSpace N) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (⇑(directionTest b f)) :=
  hf.smul_right (f' := fun _ => b)

theorem scalarFlip_involutive (i : Fin 3) : Function.Involutive (scalarFlip i) := by
  intro f
  apply SchwartzMap.ext
  intro x
  rw [scalarFlip_apply,scalarFlip_apply,planeFlip_involutive i x]

private theorem samplePoint_nonpos_of_outside (r : Scale) (i : Fin 3) (x : Site)
    (hx : ¬ 0 ≤ 2 * x i) : samplePoint r x i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : x i ≤ 0)) r.property.le

variable (hr : IsReflectionPositiveState ν.toMeasure)
  (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
  (i : Fin 3) (b : SpinSpace N) (A : ℝ)
  (hA : ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    (∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure) =
      A * ∫ p : Point 2 × Point 2, f p.1 * g p.2 /
        (4 * Real.pi * Real.sqrt (∑ j, (p.1 j - p.2 j)^2)))

include hA in
theorem integral_reflected_laplace_zero (f : RealTest) (hf : HasCompactSupport (⇑f))
    (hF : ∀ x : Point 2, x i ≤ 0 → f x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) *
      ω (directionTest b (negativeLaplace (scalarFlip i f))) ∂μ.toMeasure) = 0 := by
  rw [hA _ _ (hasCompactSupport_negativeLaplace hf)
    (hasCompactSupport_negativeLaplace (hasCompactSupport_scalarFlip i hf)),
    integral_negativeLaplace_newton_pair f _ hf]
  have he (x : Point 2) : f x * negativeLaplace (scalarFlip i f) x = 0 := by
    rcases le_total (x i) 0 with hx | hx
    · rw [hF x hx,zero_mul]
    · have hflip : planeFlip i x i ≤ 0 := by simpa [planeFlip_apply] using hx
      rw [← scalarFlip_negativeLaplace,scalarFlip_apply,
        negativeLaplace_zero_of_nonpos i f hF _ hflip,mul_zero]
  simp only [he,integral_zero,mul_zero]

include hr hA in
theorem integral_reflected_laplace_mul_prod_zero_scaled {s : ℕ → ℝ}
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, x i ≤ 0 → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace (scalarFlip i f))) *
      (∏ j, ω (g j)) ∂μ.toMeasure) = 0 := by
  have hc : HasCubicSymmetry ν := hr.cubic
  refine integral_reflected_mul_prod_eq_zero_scaled (hr.axis i 0) (hc.axis hr.stationary i 0)
    (planeFlip_involutive i) (fun r => samplePoint_axisReflection r i) hl
    (directionTest b (negativeLaplace f)) _ g (fun j => vectorFlip i (g j))
    (hasCompactSupport_directionTest b (hasCompactSupport_negativeLaplace hf)) hg
    (.of_forall fun k x hx => ?_) (.of_forall fun k j x hx => ?_) ?_
    (fun j => vectorFlip_apply i (g j)) (integral_reflected_laplace_zero i b A hA f hf hF)
  · rw [directionTest_apply,negativeLaplace_zero_of_nonpos i f hF _
      (samplePoint_nonpos_of_outside (R k) i x hx),zero_smul]
  · exact hG j _ (samplePoint_nonpos_of_outside (R k) i x hx)
  · intro y
    rw [← scalarFlip_negativeLaplace,← vectorFlip_directionTest,vectorFlip_apply]

include hr hA in
/-- A one-sided Laplace insertion vanishes for a limit in arbitrary normalizations. -/
theorem integral_laplace_mul_prod_zero_scaled {s : ℕ → ℝ}
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, 0 ≤ x i → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) *
      (∏ j, ω (g j)) ∂μ.toMeasure) = 0 := by
  have hflip (x : Point 2) (hx : x i ≤ 0) : scalarFlip i f x = 0 :=
    hF (planeFlip i x) (by simpa [planeFlip_apply] using hx)
  simpa only [scalarFlip_involutive i f] using
    integral_reflected_laplace_mul_prod_zero_scaled hr i b A hA hl (scalarFlip i f) g
      (hasCompactSupport_scalarFlip i hf) hg hflip hG

include hr hl hA in
theorem integral_reflected_laplace_mul_prod_zero (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, x i ≤ 0 → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace (scalarFlip i f))) *
      (∏ j, ω (g j)) ∂μ.toMeasure) = 0 :=
  integral_reflected_laplace_mul_prod_zero_scaled hr i b A hA (fieldLimit_one_smul hl) f g hf hg
    hF hG

include hr hl hA in
theorem integral_laplace_mul_prod_zero (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, 0 ≤ x i → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) *
      (∏ j, ω (g j)) ∂μ.toMeasure) = 0 :=
  integral_laplace_mul_prod_zero_scaled hr i b A hA (fieldLimit_one_smul hl) f g hf hg hF hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
