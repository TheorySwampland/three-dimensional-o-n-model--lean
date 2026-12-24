module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Overlap
public import ONModel3D.StatisticalMechanics.ExternalField.Result

/-! A phase of maximal magnetization is the limit of free finite regions in a
homogeneous field along its mean spin. The pairings of predictions from
finitely many spins pass through both limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane ExternalField
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {S : Finset Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The field factor of a pattern. -/
def factor (e : Spin N) (S : Finset Site) (h : ℝ) (v : Pattern N S) : ℝ :=
  Real.exp (h * ∑ i, ⟪e.val,(v i).val⟫_ℝ)

theorem continuous_factor (e : Spin N) (S : Finset Site) :
    Continuous fun p : ℝ × Pattern N S => factor e S p.1 p.2 :=
  (continuous_fst.mul (continuous_finsetSum _ fun i _ => continuous_const.inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)))).rexp

/-- The normalization of the update in the field. -/
def total (β : ℝ) (e : Spin N) (S : Finset Site) (p : ℝ × SpinConfiguration N) : ℝ :=
  ∫ v, conditionalDensity β S p.2 v * factor e S p.1 v ∂reference N S

theorem continuous_integrand (β : ℝ) (e : Spin N) (S : Finset Site) :
    Continuous fun p : (ℝ × SpinConfiguration N) × Pattern N S =>
      conditionalDensity β S p.1.2 p.2 * factor e S p.1.1 p.2 :=
  ((continuous_conditionalDensity N S).comp ((continuous_const.prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).mul
      ((continuous_factor e S).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

theorem continuous_total (β : ℝ) (e : Spin N) (S : Finset Site) :
    Continuous (total β e S) := by
  let f (p : ℝ × SpinConfiguration N) (v : Pattern N S) : ℝ :=
    conditionalDensity β S p.2 v * factor e S p.1 v
  have hf : Continuous f.uncurry := continuous_integrand β e S
  have ht := continuous_parametric_integral_of_continuous (μ := reference N S) hf isCompact_univ
  rw [Measure.restrict_univ] at ht
  exact ht

theorem resample_eq (β : ℝ) (S : Finset Site) (G : C(SpinConfiguration N,ℝ))
    (σ : SpinConfiguration N) : resample β S G σ =
      ∫ v, G (fillRegion S σ v) * conditionalDensity β S σ v ∂reference N S := by
  simp only [resample,finiteExpectation,conditionalDensity,← mul_div_assoc,integral_div]

theorem total_eq (β h : ℝ) (e : Spin N) (S : Finset Site) (σ : SpinConfiguration N) :
    total β e S (h,σ) = resample β S (fieldTilt e h S) σ := by
  rw [resample_eq]
  exact integral_congr_ae (.of_forall fun v => by
    simp only [fieldTilt_fill,factor,mul_comm])

theorem total_pos (β : ℝ) (e : Spin N) (S : Finset Site) (p : ℝ × SpinConfiguration N) :
    0 < total β e S p := (total_eq β p.1 e S p.2).symm ▸ resample_pos (fieldTilt_pos e p.1 S) p.2

/-- The update density of finitely many spins as a function of the field. -/
def fieldKernel (β : ℝ) (e : Spin N) (S : Finset Site) :
    C(ℝ × SpinConfiguration N × Pattern N S,ℝ) :=
  ⟨fun p => conditionalDensity β S p.2.1 p.2.2 * factor e S p.1 p.2.2 / total β e S (p.1,p.2.1),
    ((continuous_integrand β e S).comp ((continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).div
        ((continuous_total β e S).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
          fun _ => (total_pos β e S _).ne'⟩

theorem fieldKernel_pos (β : ℝ) (e : Spin N) (S : Finset Site)
    (p : ℝ × SpinConfiguration N × Pattern N S) : 0 < fieldKernel β e S p :=
  div_pos (mul_pos (conditionalDensity_pos β S p.2.1 p.2.2) (Real.exp_pos _)) (total_pos β e S _)

theorem fieldKernel_resampled (hr : ∀ H : C(SpinConfiguration N,ℝ),
    (∫ σ, H σ ∂μ.toMeasure) = ∫ σ, fieldResample β e h S H σ ∂μ.toMeasure) :
    Resampled (slice (fieldKernel β e S) h) μ := by
  intro H
  rw [hr H]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [fieldResample_eq,← total_eq,resample_eq,← integral_div]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have ht : fieldTilt e h S (fillRegion S σ v) = factor e S h v := fieldTilt_fill e h S σ v
  change H (fillRegion S σ v) * fieldTilt e h S (fillRegion S σ v) *
    conditionalDensity β S σ v / total β e S (h,σ) = H (fillRegion S σ v) *
      (conditionalDensity β S σ v * factor e S h v / total β e S (h,σ))
  rw [ht]
  ring

variable (F G : C(SpinConfiguration N,ℝ))

theorem tendsto_overlap_free (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun Λ => overlap (freeLaw β e h Λ) S F G) atTop
      (𝓝 (overlap (selectedState N β e h) S F G)) := by
  have hs := selectedState_spec hN hβ e hh
  refine tendsto_overlap (κ := fieldKernel β e S) (fieldKernel_pos β e S)
    (tendsto_const_nhds (x := h)) hs.free ?_ (fieldKernel_resampled fun H =>
      isFieldGibbs_iff.mp hs.gibbs S H) F G
  filter_upwards [eventually_ge_atTop (neighborhood S)] with Λ hΛ
  exact fieldKernel_resampled fun H => integral_fieldResample_volume β e h hΛ 0 _ H

theorem selectedState_eq (hβ : 0 < β) (hν : IsPhase β ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    selectedState N β e 0 = ν := by
  rw [selectedState_zero]
  exact ((zeroState_iff hβ e ν).mp ⟨hν.stationary,hν.gibbs,he⟩).symm

theorem tendsto_removal (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    Tendsto (fun h => selectedState N β e h) (𝓝[>] 0) (𝓝 ν) := by
  have h := (selectsPhases hN).removal β hβ e
  have hm : Tendsto (fun h : ℝ => (β,e,h)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.2.2}] (β,e,0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ => (β,e,h)) 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact le_of_lt hh
  have ht := h.tendsto.comp hm
  dsimp only at ht
  rwa [selectedState_eq hβ hν he] at ht

theorem tendsto_overlap_removal (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    Tendsto (fun h => overlap (selectedState N β e h) S F G) (𝓝[>] 0) (𝓝 (overlap ν S F G)) := by
  refine tendsto_overlap (κ := fieldKernel β e S) (fieldKernel_pos β e S)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (tendsto_removal hN hβ hν he) ?_
    (fieldKernel_resampled fun H => isFieldGibbs_iff.mp (isFieldGibbs_zero.mpr hν.gibbs) S H) F G
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact fieldKernel_resampled fun H =>
    isFieldGibbs_iff.mp (selectedState_spec hN hβ e hh).gibbs S H

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
