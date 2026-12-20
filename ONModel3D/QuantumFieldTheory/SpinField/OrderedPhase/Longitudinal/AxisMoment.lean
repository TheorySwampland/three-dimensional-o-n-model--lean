module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique
import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Alignment
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HarmonicReading
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
import ONModel3D.StatisticalMechanics.BondTransform
import ONModel3D.StatisticalMechanics.Window

/-! The second harmonic and strict magnetization bound in
longitudinal-zero/proof.md (4) and longitudinal-zero/short.md, line 11.
Equality at the upper endpoint would force a coordinate to equal one on
the entire sphere by equivalence of the one-site marginal and the prior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem axisMoment_lower (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    (spontaneousMagnetization N β)^4 ≤ axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) := by
  have he := ergodic_of_pure hν.stationary (hν.pure hN hβ)
  have hx : 0 < magnetization ν x := hν.coordinate.symm ▸ hm
  have hy : magnetization ν y = 0 := (axisMean_axisValue ν y).symm.trans (axisMean_other hν hxy)
  have h := Hidden.harmonic_lower hxy hN hβ he hx hy (l := 2) (by decide)
  simp only [Length.harmonic_two, hν.coordinate] at h
  exact h

theorem magnetization_axis_lt_one (hg : IsGibbsState β ν) (x : Fin N) :
    magnetization ν x < 1 := by
  have hi : Integrable (fun σ => (σ 0).val x) ν.toMeasure := (integrable_spin ν 0).eval_piLp x
  have hle : (fun σ : SpinConfiguration N => (σ 0).val x) ≤ᵐ[ν.toMeasure] fun _ => (1 : ℝ) :=
    ae_of_all _ fun σ => (le_abs_self _).trans (abs_axisValue_le x (σ 0))
  have hc : (∫ _σ, (1 : ℝ) ∂ν.toMeasure) = 1 := by rw [integral_const, probReal_univ, one_smul]
  rw [magnetization_apply]
  refine lt_of_lt_of_eq ?_ hc
  refine lt_of_le_of_ne (integral_mono_ae hi (integrable_const _) hle) fun he => ?_
  have hae := (integral_eq_iff_of_ae_le hi (integrable_const _) hle).mp he
  let Λ : Finset Site := {0}
  let o : ↥Λ := ⟨0, Finset.mem_singleton_self 0⟩
  let G (η : Pattern N Λ) := (η o).val x
  have hG : Continuous G := (spinCoordinate N x).continuous.comp (continuous_apply o)
  have hr : Measurable (Λ.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : G =ᵐ[ν.toMeasure.map (Λ.restrict (π := fun _ => Spin N))] fun _ => (1 : ℝ) :=
    (ae_map_iff hr.aemeasurable (isClosed_eq hG continuous_const).measurableSet).mpr hae
  have href : G =ᵐ[reference N Λ] fun _ => (1 : ℝ) :=
    hmap.filter_mono (marginal_equivalent_reference (resamplesWindow_of_gibbs hg Λ)).2.ae_le
  have : (reference N Λ).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥Λ => sphereLaw N)
  let s : Spin N := ⟨-Length.pole x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, Length.norm_pole]⟩
  have hs := congrFun (Measure.eq_of_ae_eq href hG continuous_const) (fun _ => s)
  change (-Length.pole x) x = 1 at hs
  norm_num [Length.pole_apply] at hs

theorem spontaneousMagnetization_lt_one (hν : Face.IsMaximal β x ν) (_hβ : 0 < β) :
    spontaneousMagnetization N β < 1 :=
  hν.coordinate.symm.trans_lt (magnetization_axis_lt_one hν.gibbs x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
