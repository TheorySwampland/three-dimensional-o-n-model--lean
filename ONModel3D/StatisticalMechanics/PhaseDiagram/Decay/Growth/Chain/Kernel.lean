module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Order
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The law of the open chain as a kernel, for a family of graphs whose
rates and partition functions depend measurably on a parameter. The mixture
over the transverse configuration in large-charge/orderhit.md uses it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

variable {X I E : Type} [MeasurableSpace X] [DecidableEq I]

theorem measurable_hold_family (a : I) {F : X × History I → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : X × History I => hold a (fun h => F (p.1,h)) p.2 := by
  let S : Set ((X × History I) × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1.2 0 a}
  have hq : Measurable fun p : (X × History I) × ℝ => p.1.2 0 a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet S := by
    change MeasurableSet ({p : (X × History I) × ℝ | 0 < p.2} ∩ {p | p.2 < p.1.2 0 a})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd hq)
  have hr : Measurable fun p : (X × History I) × ℝ => (p.1.1,record a p.1.2 p.2) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_record a).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hm := ((hF.comp hr).indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert hm using 1
  funext p
  rw [hold,← lintegral_indicator measurableSet_Ioo]
  rfl

variable [Fintype E] {g : X → Graph I E}

theorem measurable_run_family (hJ : ∀ a b, Measurable fun x => (g x).jump a b) (a : I) (w : List I)
    {F : X × History I → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : X × History I => run (g p.1) a w (fun h => F (p.1,h)) p.2 := by
  induction w generalizing a with
  | nil => exact hF
  | cons j w ih =>
    exact (((hJ a j).comp measurable_fst).ennreal_ofReal).mul (measurable_hold_family a (ih j))

variable [Fintype I]

theorem measurable_law (hJ : ∀ a b, Measurable fun x => (g x).jump a b)
    (hV : Measurable fun p : X × (I → ℝ) => vacuum (g p.1) p.2) (a b : I) :
    Measurable fun x => law (g x) a b := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hp : Measurable fun p : X × History I => (p.1,p.2 0) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hF : Measurable fun p : X × History I =>
      s.indicator (fun h => ENNReal.ofReal (vacuum (g p.1) (h 0))) p.2 := by
    have hm := (hV.comp hp).ennreal_ofReal.indicator (hs.preimage measurable_snd)
    exact hm
  have he (x : X) : law (g x) a b s = (ENNReal.ofReal (vacuum (g x) 1))⁻¹ *
      ∑' w, if finish a w = b then run (g x) a w (hold b
        (fun h => s.indicator (fun h => ENNReal.ofReal (vacuum (g x) (h 0))) h)) (initial 1) else 0 := by
    rw [law,smul_apply,smul_eq_mul,withDensity_apply _ hs,← lintegral_indicator hs,
      Walk.paths_eval]
    exact hF.comp (measurable_const.prodMk measurable_id)
  simp only [he]
  refine ((hV.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.inv).mul
    (Measurable.tsum fun w => ?_)
  split
  · exact (measurable_run_family hJ a w (measurable_hold_family b hF)).comp
      (measurable_id.prodMk measurable_const)
  · exact measurable_const

/-- The chain from `a` to `b` in the graph of the given parameter. -/
def chain (hJ : ∀ a b, Measurable fun x => (g x).jump a b)
    (hV : Measurable fun p : X × (I → ℝ) => vacuum (g p.1) p.2) (a b : I) :
    Kernel X (History I) := ⟨fun x => law (g x) a b,measurable_law hJ hV a b⟩

theorem law_le (g : Graph I E) (a b : I) : law g a b Set.univ ≤ 1 := by
  rw [total]
  refine (ENNReal.ofReal_le_ofReal (response_le g 1 a b)).trans ?_
  simp

instance finite_chain (hJ : ∀ a b, Measurable fun x => (g x).jump a b)
    (hV : Measurable fun p : X × (I → ℝ) => vacuum (g p.1) p.2) (a b : I) :
    IsFiniteKernel (chain hJ hV a b) :=
  ⟨1,ENNReal.one_lt_top,fun x => law_le (g x) a b⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
