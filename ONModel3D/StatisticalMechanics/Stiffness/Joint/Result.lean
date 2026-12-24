module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.JointExponential

/-! The joint field of a current and a spin component converges to a centered
Gaussian field in all moments and in all exponential means along all scales. Tests
are closed under linear combinations, so this fixes the joint law of finitely many
currents and spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {κ c m a : ℝ}
  (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hS : HasSystems β ν T y κ c m)
  (ha : HasSpinPair ν y a)

include hβ hν hT hS ha

omit hβ hν hT in
theorem HasSystems.coe_variance {v : Test} (hv : Compact v) :
    (variance κ c m a v : ℝ) = covariance κ c m a v v :=
  Real.coe_toNNReal _ (hS.covariance_nonneg ha hv)

/-- Exponential means at every complex argument. Imaginary arguments give the
characteristic function. -/
theorem HasSystems.tendsto_cexp {v : Test} (hv : Compact v) (z : ℂ) :
    Tendsto (fun r => ∫ σ, Complex.exp (z * jointField β T (magnetization ν) y r v σ)
      ∂ν.toMeasure) atTop (𝓝 (Complex.exp (covariance κ c m a v v * z^2 / 2))) := by
  let X (r : Scale) := jointField β T (magnetization ν) y r v
  have hX (r) : Continuous (X r) := continuous_jointField _ _ _ _
  have hm (r) : AEMeasurable (X r) ν.toMeasure := (hX r).measurable.aemeasurable
  let ρ (r : Scale) : Measure ℝ := ν.toMeasure.map (X r)
  have hp (r : Scale) : IsProbabilityMeasure (ρ r) :=
    (Measure.isProbabilityMeasure_map_iff (hm r)).mpr inferInstance
  have he (r) {f : ℝ → ℝ} (hf : Continuous f) : ∫ x, f x ∂ρ r = ∫ σ, f (X r σ) ∂ν.toMeasure :=
    integral_map (hm r) hf.aestronglyMeasurable
  have h := tendsto_transform (ρ := ρ) (l := atTop) (v := variance κ c m a v) (fun n => ?_)
    (fun r s => ?_) (fun s => ?_) z
  · have hc := hS.coe_variance ha hv
    have h1 : (((variance κ c m a v : NNReal) : ℝ) : ℂ) = (covariance κ c m a v v : ℂ) := by
      rw [hc]
    rw [h1] at h
    refine h.congr fun r => ?_
    exact integral_map (hm r)
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (z * x)).aestronglyMeasurable
  · simp only [he _ (continuous_pow n)]
    exact hS.tendsto_moment ha hv n
  · refine (integrable_map_measure (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (s * |x|)).aestronglyMeasurable (hm r)).mpr ?_
    exact integrable_continuous ((by fun_prop : Continuous fun x : ℝ =>
      Real.exp (s * |x|)).comp (hX r))
  · obtain ⟨C, hC⟩ := exists_jointField_exponential_bound hβ hν hT y v s
    refine ⟨C, hC.mono fun r h1 => ?_⟩
    rwa [he r (by fun_prop : Continuous fun x : ℝ => Real.exp (s * |x|))]

/-- Exponential means at every real argument. -/
theorem HasSystems.tendsto_exp {v : Test} (hv : Compact v) (t : ℝ) :
    Tendsto (fun r => ∫ σ, Real.exp (t * jointField β T (magnetization ν) y r v σ) ∂ν.toMeasure)
      atTop (𝓝 (Real.exp (covariance κ c m a v v * t^2 / 2))) := by
  have h := hS.tendsto_cexp hβ hν hT ha hv t
  have h1 := (Complex.continuous_re.tendsto _).comp h
  have h2 : (Complex.exp ((covariance κ c m a v v : ℂ) * (t:ℂ)^2 / 2)).re =
      Real.exp (covariance κ c m a v v * t^2 / 2) := by
    rw [← Complex.exp_ofReal_re]
    push_cast
    rfl
  rw [h2] at h1
  refine h1.congr fun r => ?_
  have h3 : (∫ σ, Complex.exp (t * jointField β T (magnetization ν) y r v σ) ∂ν.toMeasure) =
      ((∫ σ, Real.exp (t * jointField β T (magnetization ν) y r v σ) ∂ν.toMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    push_cast
    rfl
  change (∫ σ, Complex.exp (t * jointField β T (magnetization ν) y r v σ) ∂ν.toMeasure).re = _
  rw [h3, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
