module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ConditionalMode
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PhaseLaw

/-! Decay of the correlation along the normal rules out a nondecaying
component of the conditional Hankel sequences. The one-dimensional
spectral theorem then gives a density in the normal angle, before any
absolute continuity of the transverse marginal is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory UnitAddTorus Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology ComplexConjugate

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}
  {u : Fin 2 → Site} {v : Site}

open ProbabilityTheory

theorem Represents.conditional_mean (hρ : Represents G ρ) (u : Fin 2 → Site) (v : Site) (n : ℕ) :
    let μ := (frameLaw ρ u v).toMeasure
    (∫ q, (conditionalMode μ q n).re ∂μ.fst) = G (n • v) := by
  have hm := hρ.frame_moment u v 0 0 n
  simp only [mFourier_zero,ContinuousMap.one_apply,map_one,one_mul,sub_self,add_zero] at hm
  have hw := weightedMode_re (frameLaw ρ u v).toMeasure 1 n
  simp only [weightedMode,ContinuousMap.one_apply,norm_one,one_pow,one_smul,one_mul] at hw
  exact hw.symm.trans ((congrArg Complex.re hm).trans (Complex.ofReal_re _))

theorem Frame.conditional_decay (h : Frame G u v) (hρ : RegularInput G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, Tendsto (fun n => (conditionalMode μ q n).re) atTop (𝓝 0) := by
  let μ := (frameLaw ρ u v).toMeasure
  apply ae_hankel_decay (fun n => (integrable_conditionalMode μ n).re)
    (fun q n => (Complex.abs_re_le_norm _).trans (norm_conditionalMode_le μ q n))
    (h.conditionalMode_hankel hρ.modes)
  have ht : Tendsto (fun n : ℕ => G (n • v)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using hρ.decay.comp (tendsto_layer_site h.nonzero 0)
  exact ht.congr fun n => (hρ.modes.conditional_mean u v n).symm

theorem Frame.conditional_phaseLaw (h : Frame G u v) (hρ : RegularInput G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, ∃ g, AngularDensity (fun n => (conditionalMode μ q n).re) g ∧
      μ.condKernel q = phaseLaw g := by
  let μ := (frameLaw ρ u v).toMeasure
  filter_upwards [h.conditionalMode_real hρ.modes,h.conditionalMode_hankel hρ.modes,
    h.conditional_decay hρ] with q hre hp hd
  obtain ⟨g,hg⟩ := angularDensity_of_hankel hp
    ⟨1,fun n => (Complex.abs_re_le_norm _).trans (norm_conditionalMode_le μ q n)⟩ hd
  refine ⟨g,hg,hg.measure_eq fun n => ?_⟩
  exact Complex.ext (Complex.ofReal_re _).symm ((hre n).trans (Complex.ofReal_im _).symm)

theorem Frame.absolutelyContinuous (h : Frame G u v) (hρ : RegularInput G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    μ ≪ μ.fst.prod AddCircle.haarAddCircle := by
  let μ := (frameLaw ρ u v).toMeasure
  have ha : ∀ᵐ q ∂μ.fst, μ.condKernel q ≪
      (Kernel.const TransverseTorus (AddCircle.haarAddCircle : Measure UnitAddCircle)) q := by
    filter_upwards [h.conditional_phaseLaw hρ] with q hq
    obtain ⟨g,_,hg⟩ := hq
    rw [hg,Kernel.const_apply]
    exact phaseLaw_ac g
  simpa only [Measure.compProd_const,μ.disintegrate μ.condKernel] using
    Measure.AbsolutelyContinuous.compProd_right ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
