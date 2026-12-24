module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Field
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SelectionLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase

/-! Periodic laws with a vanishing aligned field converge to the phase whose
mean lies on the same coordinate axis, for every number of components. The
finite volume comparison of currents and contacts passes to this phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter MeasureTheory PhaseDiagram
open scoped Topology
open FixedCenter.Large
open FixedCenter.Large.Spectrum (Table continuous_latticeFlow continuous_latticeCost)
open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {β : ℝ} {i j e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_fieldState (h : Face.IsMaximal β e μ) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)) atTop (𝓝 μ) := by
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hh : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hm := (spontaneousMagnetization_mem_Icc N β).1
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs_of_field_tendsto (hh.mono_left hU)
    (fun S => (hs.eventually (quotient_eventual S)).filter_mono hU) hu
  have hf : Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) => magnetization ν e) :=
    (EuclideanSpace.proj e).continuous.comp (continuous_magnetization N)
  have he : magnetization (U.map u).lim e = spontaneousMagnetization N β :=
    tendsto_nhds_unique ((hf.tendsto _).comp hu) (h.tendsto_field_coordinate.mono_left hU)
  have hl : ‖magnetization μ‖ = spontaneousMagnetization N β := by
    rw [h.mean, norm_smul, Real.norm_of_nonneg hm]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hv := (maximal_phase hβ h.stationary h.gibbs hl).2 _ ht hg
    ((Face.IsMaximal.mean ⟨ht,hg,he⟩).trans h.mean.symm)
  rw [← hv]
  exact hu

theorem tendsto_field_integral (h : Face.IsMaximal β e μ) (hβ : 0 < β)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Tendsto (fun m : ℕ => ∫ σ, F σ ∂(fieldState β (quotient (m^2)) e (1/m)).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂μ.toMeasure)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_fieldState h hβ))
    (BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩)

/-- Mean square current and contact term of a finite table in an aligned phase. -/
theorem aligned_variance_le (h : Face.IsMaximal β e μ) (hβ : 0 < β) (hij : i ≠ j) (a : Table) :
    (∫ σ, (latticeFlow β i j a σ)^2 ∂μ.toMeasure) ≤ ∫ σ, latticeCost β i j a σ ∂μ.toMeasure := by
  classical
  refine le_of_tendsto_of_tendsto
    (tendsto_field_integral h hβ ((continuous_latticeFlow a).pow 2))
    (tendsto_field_integral h hβ (continuous_latticeCost a)) ?_
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hs.eventually (quotient_eventual (a.support.image Prod.fst))] with m hm
  refine field_variance_le hβ.le hij (by positivity) fun x hx y hy hxy => ?_
  exact Prod.ext (hm (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (Prod.ext_iff.mp hxy).1)
      (Prod.ext_iff.mp hxy).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
