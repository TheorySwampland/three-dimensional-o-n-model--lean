module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Law

/-! The normalized angle tables have densities with respect to ordinary box volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

variable (h : Box d) (hf : Weight d f)

include h hf in
theorem Weight.mass_pos : 0 < mass d f := by
  have hp (q) := hf.pos _ (h.mem q)
  have hc := hf.cont.comp (x_cont d)
  have hh := integral_exp_pos (μ := (volume : Measure (V → I)))
    (f := fun q => Real.log (f (x d q)))
    ((hc.log (fun q => (hp q).ne')).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  simpa only [Real.exp_log (hp _),mass] using hh

include h hf in
theorem Weight.normalizer : 0 < (∏ i, d i) * mass d f :=
  mul_pos (prod_pos fun i _ => h.pos i) (hf.mass_pos h)

include h hf in
theorem Weight.hasDensity : Transport.HasDensity (Set.Icc 0 d) (density d f) (law d f) :=
  ⟨(hf.cont.div_const _).continuousOn,fun w hw => div_pos (hf.pos w hw) (hf.normalizer h), rfl⟩

include h hf in
theorem Weight.integral (hg : ContinuousOn g (Set.Icc 0 d)) :
    ∫ w, g w ∂law d f = (∫ q, f (x d q) * g (x d q)) / mass d f := by
  have hm : Measurable (density d f) := (hf.cont.div_const _).measurable
  rw [law,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ha : ∀ᵐ w ∂volume.restrict (Set.Icc 0 d),
      (ENNReal.ofReal (density d f w)).toReal • g w = density d f w * g w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    rw [smul_eq_mul,ENNReal.toReal_ofReal ((hf.hasDensity h).pos w hw).le]

  rw [integral_congr_ae ha]
  simp only [density,div_mul_eq_mul_div,integral_div]
  rw [Heat.integral_box_of_continuousOn (f := fun w => f w * g w) h.pos (hf.cont.continuousOn.mul hg)]
  exact mul_div_mul_left _ _ (prod_pos fun i (_ : i ∈ univ) => h.pos i).ne'

include h hf in
theorem Weight.prob : IsProbabilityMeasure (law d f) := by
  have he := hf.integral h (continuousOn_const (c := (1:ℝ)))
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def] at he
  change ((law d f) Set.univ).toReal = mass d f / mass d f at he
  rw [div_self (hf.mass_pos h).ne'] at he
  have hh : law d f Set.univ ≠ ⊤ := by
    intro hu; rw [hu,ENNReal.toReal_top] at he; exact zero_ne_one he
  exact ⟨by rw [← ENNReal.ofReal_toReal hh,he,ENNReal.ofReal_one]⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
