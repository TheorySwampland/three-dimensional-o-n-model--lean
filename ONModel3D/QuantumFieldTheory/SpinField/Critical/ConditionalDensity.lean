module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ConditionalMode
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularMeasure

/-! The nondecaying part of each conditional sequence is nonnegative.
Its transverse average vanishes by mixing. Thus almost every conditional
sequence has the angular Poisson density with both directional bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

theorem ae_hankel_decay {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {a : X → ℕ → ℝ} (hi : ∀ n, Integrable (fun x => a x n) m)
    (hb : ∀ x n, |a x n| ≤ 1) (hp : ∀ᵐ x ∂m, HankelPositive (a x))
    (ht : Tendsto (fun n => ∫ x, a x n ∂m) atTop (𝓝 0)) :
    ∀ᵐ x ∂m, Tendsto (a x) atTop (𝓝 0) := by
  let g (x : X) := ⨅ n, a x n
  have hl (x) (hx : HankelPositive (a x)) : BddBelow (Set.range (a x)) :=
    ⟨0,by rintro _ ⟨n,rfl⟩; exact hx.nonneg n⟩
  have ha : ∀ᵐ x ∂m, Tendsto (a x) atTop (𝓝 (g x)) := by
    filter_upwards [hp] with x hx
    apply tendsto_atTop_ciInf _ (hl x hx)
    exact antitone_nat_of_succ_le fun n =>
      sub_nonneg.mp (hx.completeMonotone ⟨1,hb x⟩ 1 n)
  have hg : 0 ≤ᵐ[m] g := hp.mono fun _ hx => le_ciInf hx.nonneg
  have hgi : Integrable g m := by
    refine (integrable_const (1:ℝ)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ha) ?_
    filter_upwards [hg,hp] with x hx hx'
    rw [Real.norm_of_nonneg hx]
    exact (ciInf_le (hl x hx') 0).trans ((le_abs_self _).trans (hb x 0))
  have he : (∫ x, g x ∂m) = 0 := by
    refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
      (integral_nonneg_of_ae hg)
    exact integral_mono_ae hgi (hi n) (hp.mono fun x hx => ciInf_le (hl x hx) n)
  filter_upwards [ha,(integral_eq_zero_iff_of_nonneg_ae hg hgi).mp he] with x hx h0
  exact (show g x = 0 from h0) ▸ hx

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}

theorem RepresentsSpinCorrelation.conditional_mean (hρ : RepresentsSpinCorrelation ν ρ)
    (u : Fin 2 → Site) (v : Site) (n : ℕ) :
    let μ := (frameLaw ρ u v).toMeasure
    (∫ q, (conditionalMode μ q n).re ∂μ.fst) = spinTwoPoint ν (n • v) := by
  let μ := (frameLaw ρ u v).toMeasure
  have h := hρ.frame_moment u v 0 0 n
  simp only [mFourier_zero,ContinuousMap.one_apply,map_one,one_mul,sub_self,add_zero] at h
  have hw := weightedMode_re μ 1 n
  simp only [weightedMode,ContinuousMap.one_apply,norm_one,one_pow,one_smul,one_mul] at hw
  exact hw.symm.trans ((congrArg Complex.re h).trans (Complex.ofReal_re _))

theorem FrameReflection.conditional_decay (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, Tendsto (fun n => (conditionalMode μ q n).re) atTop (𝓝 0) := by
  let μ := (frameLaw ρ u v).toMeasure
  apply ae_hankel_decay (fun n => (integrable_conditionalMode μ n).re)
    (fun q n => (Complex.abs_re_le_norm _).trans (norm_conditionalMode_le μ q n))
    (h.conditionalMode_hankel hρ)
  have he (n) : (∫ q, (conditionalMode μ q n).re ∂μ.fst) = spinTwoPoint ν (n • v) :=
    hρ.conditional_mean u v n
  have ht : Tendsto (fun n : ℕ => spinTwoPoint ν (n • v)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using
      (spinTwoPoint_tendsto_zero hr hs).comp (tendsto_layer_site h.nonzero 0)
  exact ht.congr fun n => (he n).symm

theorem FrameReflection.conditional_density (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, (∀ n, (conditionalMode μ q n).im = 0) ∧
      ∃ g, AngularDensity (fun n => (conditionalMode μ q n).re) g := by
  let μ := (frameLaw ρ u v).toMeasure
  filter_upwards [h.conditionalMode_real hρ,h.conditionalMode_hankel hρ,
    h.conditional_decay hρ hr hs] with q hreal hpos hlim
  exact ⟨hreal,angularDensity_of_hankel hpos
    ⟨1,fun n => (Complex.abs_re_le_norm _).trans (norm_conditionalMode_le μ q n)⟩ hlim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
