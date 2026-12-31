module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Record

/-! The posterior kernel samples a new history compatible with the
disclosed record. It keeps the exact pins and depends only on the
record, without choosing versions separately on null sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

namespace Weight

variable (w : Weight Λ W) (D : Evidence W)

def row (x : (Pattern 2 Λ × W)) : Measure (Pattern 2 Λ × W) :=
  ((base Λ W).withDensity (w.chance D x)).map (pin D.pins x)

theorem read_row {f : (Pattern 2 Λ × W) → ℝ≥0∞} (hf : Measurable f) (x : (Pattern 2 Λ × W)) :
    (∫⁻ y, f y ∂w.row D x) =
      ∫⁻ y, w.chance D x y * f (pin D.pins x y) ∂base Λ W := by
  have hp : Measurable (pin D.pins x) :=
    (measurable_pin _).comp (measurable_const.prodMk measurable_id)
  have hc : Measurable (w.chance D x) :=
    (w.measurable_chance D).comp (measurable_const.prodMk measurable_id)
  rw [row,lintegral_map hf hp]
  exact lintegral_withDensity_eq_lintegral_mul _ hc (hf.comp hp)

theorem row_apply {s : Set (Pattern 2 Λ × W)} (hs : MeasurableSet s) (x : (Pattern 2 Λ × W)) :
    w.row D x s = ∫⁻ y, w.chance D x y * s.indicator 1 (pin D.pins x y) ∂base Λ W := by
  rw [← w.read_row D (measurable_one.indicator hs),lintegral_indicator_one hs]

def posterior : Kernel (Pattern 2 Λ × W) (Pattern 2 Λ × W) := by
  refine ⟨w.row D,Measure.measurable_of_measurable_coe _ ?_⟩
  intro s hs
  simp_rw [w.row_apply D hs]
  exact ((w.measurable_chance D).mul
    ((measurable_one.indicator hs).comp (measurable_pin D.pins))).lintegral_prod_right'

instance : IsMarkovKernel (w.posterior D) := by
  refine ⟨fun x => ⟨?_⟩⟩
  change w.row D x Set.univ = 1
  simpa only [w.row_apply D MeasurableSet.univ,Set.indicator_univ,Pi.one_apply,mul_one]
    using w.total D x

theorem read {f : (Pattern 2 Λ × W) → ℝ≥0∞} (hf : Measurable f) (x : (Pattern 2 Λ × W)) :
    (∫⁻ y, f y ∂w.posterior D x) =
      ∫⁻ y, w.chance D x y * f (pin D.pins x y) ∂base Λ W :=
  w.read_row D hf x

theorem same {x y : (Pattern 2 Λ × W)} (h : D.same x y) : w.posterior D x = w.posterior D y := by
  change w.row D x = w.row D y
  rw [row,row,w.chance_same D h,show pin D.pins x = pin D.pins y from funext h.pin]

theorem stay (x : (Pattern 2 Λ × W)) : ∀ᵐ y ∂w.posterior D x, D.same x y := by
  have hp : Measurable (pin D.pins x) :=
    (measurable_pin _).comp (measurable_const.prodMk measurable_id)
  have hc : Measurable (w.chance D x) :=
    (w.measurable_chance D).comp (measurable_const.prodMk measurable_id)
  change ∀ᵐ y ∂w.row D x, D.same x y
  have hs : MeasurableSet {y : (Pattern 2 Λ × W) | D.same x y} := by
    have hu : MeasurableSet {y : (Pattern 2 Λ × W) | D.code x.2 y.2} :=
      measurable_snd (Set.toFinite {z : W | D.code x.2 z}).measurableSet
    have hr (y : (Pattern 2 Λ × W)) : D.same x y ↔
        (∀ i : ↥Λ, i.val ∈ D.pins → x.1 i = y.1 i) ∧ D.code x.2 y.2 :=
      ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
    simp only [hr]
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ hu
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp measurable_fst)
  unfold row
  apply (ae_map_iff hp.aemeasurable hs).mpr
  exact (ae_withDensity_iff hc).mpr (.of_forall fun y hy => by
    have hd : D.code x.2 y.2 := Classical.byContradiction fun h => hy (by simp [chance,piece,h])
    exact Evidence.holds hd)

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
