module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SelectionLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase

/-! Finite graphs in a common axial field, continuity/small.md, line 25,
and continuity/face.md, line 77. The all-dimensional uniqueness theorem
identifies the cluster law also in the scalar and planar cases. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology
open Critical.Activation (Cell quotient quotient_eventual fieldLaw fieldState gibbs_of_field_tendsto)

variable {N : ℕ+} {β : ℝ} {e : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_axis (h : Face.IsMaximal β e ν) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)) atTop (𝓝 ν) := by
  by_cases hN : 3 ≤ N.val
  · exact h.tendsto_fieldState hN hβ
  have hm : ‖magnetization ν‖ = spontaneousMagnetization N β := by
    rw [h.mean, norm_smul, Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hh : Tendsto (fun m : ℕ => 1/(m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht, hg⟩ := gibbs_of_field_tendsto (T := fun m => Cell (m^2))
    (p := fun m => quotient (m^2)) (hh.mono_left hU)
    (fun S => (hs.eventually (quotient_eventual S)).filter_mono hU) hu
  have hc : Continuous (fun ρ : ProbabilityMeasure (SpinConfiguration N) => magnetization ρ e) :=
    (EuclideanSpace.proj e).continuous.comp (continuous_magnetization N)
  have hmax : Face.IsMaximal β e (U.map u).lim :=
    ⟨ht, hg, tendsto_nhds_unique ((hc.tendsto _).comp hu) (h.tendsto_field_coordinate.mono_left hU)⟩
  have he := (maximal_phase hβ h.stationary h.gibbs hm).2 _ ht hg (hmax.mean.trans h.mean.symm)
  exact he ▸ hu

/-- The finite list may repeat sites, and the quotient need not separate
the list at the first few scales. -/
theorem tendsto_axis_marginal (h : Face.IsMaximal β e ν) (hβ : 0 < β)
    {T : Type} [Fintype T] (f : T → Site) :
    Tendsto (fun m : ℕ => (fieldLaw β (quotient (m^2)) e (1/m)).map
      (fun η i => η (quotient (m^2) (f i)))) atTop (𝓝 (ν.map (fun σ i => σ (f i)))) := by
  have hc : Continuous (fun (σ : SpinConfiguration N) (i : T) => σ (f i)) :=
    continuous_pi fun i => continuous_apply (f i)
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_axis h hβ)
    hc).congr fun m => ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hc.measurable (continuous_extendPeriod N (quotient (m^2))).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
