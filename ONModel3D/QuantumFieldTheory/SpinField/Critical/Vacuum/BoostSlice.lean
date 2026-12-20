module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.BoostTensor

/-! Modified from OSReconstruction, Chapter VI CoupledWard
(ModularPhysics contributors, Apache-2.0). Extend the time-slice
identity to arbitrary Schwartz tests and pass to the boundary
belonging to the same continuation stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv
open Set

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

theorem boost_tensor
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hw : TimeWard A)
    (a : Fin 2) (y : Fin k → ℝ) (hy : y ∈ osiiTimePositiveCone k)
    (phi : SchwartzMap (Fin k → ℝ) ℂ)
    (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    osiiCoupledTimeSlice A y
        (osiiCoupledBoostDeriv 2 k a (section43TimeSpatialTensor 2 k phi chi)) =
      (-Complex.I) * osiiCoupledTimeSlice A y
        (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y)
          (section43TimeSpatialTensor 2 k phi chi)) := by
  let J := G.coupledTimeSliceCLM y hy
  have hT : Continuous (fun psi : SchwartzMap (Fin k → ℝ) ℂ =>
      section43TimeSpatialTensor 2 k psi chi) := by
    have h := (nPointTimeSpatialSchwartzCLE (d := 2) (n := k)).continuous.comp
      (section43TimeSpatialTensorCLM 2 k chi).continuous
    rw [show (fun psi : SchwartzMap (Fin k → ℝ) ℂ =>
        section43TimeSpatialTensor 2 k psi chi) =
        (nPointTimeSpatialSchwartzCLE (d := 2) (n := k)) ∘
          (section43TimeSpatialTensorCLM 2 k chi) by
      funext psi
      simp only [Function.comp_apply, section43TimeSpatialTensorCLM_apply,
        section43NPointTimeSpatialTensor, ContinuousLinearEquiv.apply_symm_apply]]
    exact h
  refine (SchwartzMap.dense_hasCompactSupport_fin (m := k)).induction
    (fun psi hpsi => boost_tensor_compact G hw a y hy psi chi hpsi)
    (isClosed_eq
      ((J.continuous.comp (osiiCoupledBoostDeriv 2 k a).continuous).comp hT)
      (continuous_const.mul ((J.continuous.comp
        (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y)).continuous).comp hT))) phi

/-- Equality on all time and spatial tests by density. -/
theorem boost_slice
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hw : TimeWard A)
    (a : Fin 2) (y : Fin k → ℝ) (hy : y ∈ osiiTimePositiveCone k)
    (Phi : SchwartzMap (Section43TimeSpatialSpace 2 k) ℂ) :
    osiiCoupledTimeSlice A y (osiiCoupledBoostDeriv 2 k a Phi) =
      (-Complex.I) * osiiCoupledTimeSlice A y
        (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y) Phi) := by
  let J := G.coupledTimeSliceCLM y hy
  have heq : J.comp (osiiCoupledBoostDeriv 2 k a) =
      (-Complex.I) • J.comp (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y)) := by
    apply OSIIFullTimeStageVladimirovGrowthData.section43TimeSpatial_clm_eq_of_eq_on_timeSpatialTensor
    intro phi chi
    exact boost_tensor G hw a y hy phi chi
  exact congrArg (fun T => T Phi) heq

/-- The regulator contribution vanishes in the distributional boundary limit. -/
theorem boost_generator_zero
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (B : OSIIFullTimeStageTemperedBoundaryData A)
    (hw : TimeWard A)
    (a : Fin 2) (eta : Fin k → ℝ) (heta : eta ∈ osiiTimePositiveCone k)
    (Phi : SchwartzMap (Section43TimeSpatialSpace 2 k) ℂ) :
    B.timeSpatialBoundary (osiiCoupledBoostDeriv 2 k a Phi) = 0 := by
  let Psi := osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a eta) Phi
  have hleft := G.tendsto_coupledTimeBoundary B eta heta (osiiCoupledBoostDeriv 2 k a Phi)
  have hright : Tendsto
      (fun u : ℝ => (-Complex.I) * (u : ℂ) * osiiCoupledTimeSlice A (u • eta) Psi)
      (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun u : ℝ => (u : ℂ))
        (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun _ : ℝ => (-Complex.I)) (𝓝[>] 0) (𝓝 (-Complex.I)) :=
      tendsto_const_nhds
    simpa only [mul_zero, zero_mul] using (hc.mul hu).mul
      (G.tendsto_coupledTimeBoundary B eta heta Psi)
  have heq : (fun u : ℝ => (-Complex.I) * (u : ℂ) *
      osiiCoupledTimeSlice A (u • eta) Psi) =ᶠ[𝓝[>] 0]
      (fun u => osiiCoupledTimeSlice A (u • eta) (osiiCoupledBoostDeriv 2 k a Phi)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h := boost_slice G hw a (u • eta)
      (osiiTimePositiveCone_isCone k eta heta u hu) Phi
    rw [map_smul, osiiCoupledSpatialDeriv_smul] at h
    have hsmul : osiiCoupledTimeSlice A (u • eta) ((u : ℂ) • Psi) =
        (u : ℂ) * osiiCoupledTimeSlice A (u • eta) Psi :=
      (G.coupledTimeSliceCLM (u • eta)
        (osiiTimePositiveCone_isCone k eta heta u hu)).map_smul _ _
    change osiiCoupledTimeSlice A (u • eta) (osiiCoupledBoostDeriv 2 k a Phi) =
      (-Complex.I) * osiiCoupledTimeSlice A (u • eta) ((u : ℂ) • Psi) at h
    rw [hsmul] at h
    simpa only [mul_assoc] using h.symm
  exact tendsto_nhds_unique hleft (hright.congr' heq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
