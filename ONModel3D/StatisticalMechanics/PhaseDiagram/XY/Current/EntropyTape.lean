module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyGrid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Labelled

/-! Two independent currents in an internal window after random numbering.
For a specified tape the two factor weights and the numbering probability
combine into one factorial weight per bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {B : Type} [Fintype B] {β : ℝ}

theorem drawBox_weight (β : ℝ) (u : B → BondTape) :
    weight (fun _ => β/2) (readCounts .red u) * weight (fun _ => β/2) (readCounts .blue u) *
      (drawBox (fun e => tally (u e))).toMeasure.real {u} =
        weight (fun _ => β/2) (fun e => (u e).1) := by
  have hw : weight (fun _ => β/2) (readCounts .red u) * weight (fun _ => β/2) (readCounts .blue u) =
      ∏ e, weight (fun _ => β/2) (joint (readCounts .red u) (readCounts .blue u) e) :=
    joint_weight (fun _ => β) _ _
  rw [hw,measureReal_def,drawBox,ProbabilityMeasure.toMeasure_pi,Measure.pi_singleton,
    ENNReal.toReal_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [joint_readCounts]
  exact draw_weight β (u e)

theorem tapeLaw_atom (hβ : 0 ≤ β) (j : B ↪ LatticeBond) (u : B → BondTape) :
    ((tapeLaw hβ).toMeasure.map (fun v => v ∘ j)).real {u} =
      (limitLaw .red hβ).toMeasure.real (observation (bothArrows j) (readCounts .red u)) *
      (limitLaw .blue hβ).toMeasure.real (observation (bothArrows j) (readCounts .blue u)) *
      (drawBox (fun e => tally (u e))).toMeasure.real {u} := by
  let S := observation (bothArrows j) (readCounts .red u)
  let T := observation (bothArrows j) (readCounts .blue u)
  let c := (drawBox (fun e => tally (u e))).toMeasure {u}
  have hs : MeasurableSet (S ×ˢ T) := (measurable_observation _ _).prod (measurable_observation _ _)
  have he : (fun p : TwoCounts => (drawBox (joint p.1 p.2 ∘ j)).toMeasure {u}) =
      (S ×ˢ T).indicator (fun _ => c) := by
    funext p
    let r := sample (bothArrows j) p.1
    let b := sample (bothArrows j) p.2
    have hj : joint p.1 p.2 ∘ j = joint r b := by
      funext i z
      rcases z with ⟨a,d⟩
      cases a <;> rfl
    rw [hj]
    by_cases hp : p ∈ S ×ˢ T
    · have hr : r = readCounts .red u := hp.1
      have hb : b = readCounts .blue u := hp.2
      rw [Set.indicator_of_mem hp,hr,hb,funext (joint_readCounts u)]
    · rw [Set.indicator_of_notMem hp]
      exact drawBox_singleton_zero (r,b) u
        (fun h => hp ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
  rw [tapeLaw,number_marginal,measureReal_def,Measure.bind_apply (measurableSet_singleton _)
    (measurable_drawBox_joint j).aemeasurable,he,lintegral_indicator_const hs,pairLaw,
    ProbabilityMeasure.toMeasure_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,
    mul_comm]
  rfl

theorem tapeLaw_internal_le (hβ : 0 ≤ β) (Λ : Finset Site) (u : ↥(internalBonds Λ) → BondTape) :
    ((tapeLaw hβ).toMeasure.map (fun v => v ∘ internalEmbedding Λ)).real {u} ≤
      weight (fun _ => β/2) (fun e => (u e).1) / freePartition β Λ ^ 2 := by
  have hr := limitLaw_internal_le .red hβ Λ (readCounts .red u)
  have hb := limitLaw_internal_le .blue hβ Λ (readCounts .blue u)
  rw [tapeLaw_atom]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hr hb measureReal_nonneg (measureReal_nonneg.trans hr)) measureReal_nonneg).trans_eq ?_
  rw [div_mul_div_comm,div_mul_eq_mul_div,drawBox_weight,pow_two]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
