module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyCount
import Mathlib.MeasureTheory.Integral.Prod

/-! The boundary copy count has a first moment of surface order. This
bound also holds after a coupled change preserving the multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {β : ℝ}

theorem networkLaw_length_le (hβ : 0 ≤ β) (e : LatticeBond) :
    Integrable (fun ω : Network => ((ω.1 e).1 : ℝ)) (networkLaw hβ).toMeasure ∧
      (∫ ω : Network, ((ω.1 e).1 : ℝ) ∂(networkLaw hβ).toMeasure) ≤ 2 * β := by
  let F := fun p : TwoCounts => (count p.1 e : ℝ) + count p.2 e
  have hm : Measurable F := by
    unfold F count
    fun_prop
  have hr := (limitLaw_count .red hβ e).1.comp_fst (limitLaw .blue hβ).toMeasure
  have hb := (limitLaw_count .blue hβ e).1.comp_snd (limitLaw .red hβ).toMeasure
  have hi : Integrable F (pairLaw hβ).toMeasure := hr.add hb
  have hle (c : Colour) : (∫ m, (count m e : ℝ) ∂(limitLaw c hβ).toMeasure) ≤ β := by
    rw [(limitLaw_count c hβ e).2,readings_bondValue (state_stationary c hβ)]
    exact mul_le_of_le_one_right hβ (abs_le.mp (abs_spinTwoPoint_le_one _ _)).2
  have hu : (∫ p, F p ∂(pairLaw hβ).toMeasure) ≤ 2 * β := by
    rw [pairLaw,ProbabilityMeasure.toMeasure_prod]
    unfold F
    rw [integral_add hr hb,integral_fun_fst (fun m => (count m e : ℝ)),
      integral_fun_snd (fun m => (count m e : ℝ)),probReal_univ,probReal_univ,
      one_smul,one_smul,two_mul]
    exact add_le_add (hle .red) (hle .blue)
  have h := And.intro hi hu
  have hp := networkLaw_readPair hβ
  rw [← hp.map_eq,integrable_map_measure hm.aestronglyMeasurable hp.measurable.aemeasurable,
    integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable] at h
  simpa only [Function.comp_def,F,readPair,← Nat.cast_add,readCounts_total] using h

theorem networkLaw_boundaryCopies (hβ : 0 ≤ β) (Λ U : Finset Site) :
    Integrable (fun ω => (boundaryCopies (readRegion Λ U ω) : ℝ)) (networkLaw hβ).toMeasure ∧
      (∫ ω, (boundaryCopies (readRegion Λ U ω) : ℝ) ∂(networkLaw hβ).toMeasure) ≤
        12 * β * (Λ \ U).card := by
  have hi (e : ↥(boundaryBonds Λ U)) := networkLaw_length_le hβ e.val.val
  simp only [boundaryCopies,Nat.cast_sum]
  refine ⟨integrable_finsetSum _ (fun e _ => (hi e).1),?_⟩
  change (∫ ω : Network, ∑ e : ↥(boundaryBonds Λ U), ((ω.1 e.val.val).1 : ℝ)
    ∂(networkLaw hβ).toMeasure) ≤ _
  rw [integral_finsetSum _ (fun e _ => (hi e).1)]
  calc
    _ ≤ ∑ _ : ↥(boundaryBonds Λ U), 2 * β := Finset.sum_le_sum fun e _ => (hi e).2
    _ = ((boundaryBonds Λ U).card : ℝ) * (2 * β) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
    _ ≤ 6 * ((Λ \ U).card : ℝ) * (2 * β) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_boundaryBonds_le Λ U)
        (mul_nonneg zero_le_two hβ)
    _ = _ := by ring

theorem boundaryCopies_of_preserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Network} (hβ : 0 ≤ β) (hf : MeasurePreserving f μ (networkLaw hβ).toMeasure)
    (hg : Measurable g) (hl : ∀ᵐ ω ∂μ, ∀ e, ((g ω).1 e).1 = ((f ω).1 e).1)
    (Λ U : Finset Site) :
    Integrable (fun z => (boundaryCopies z : ℝ)) ((μ.map g).map (readRegion Λ U)) ∧
      (∫ z, (boundaryCopies z : ℝ) ∂(μ.map g).map (readRegion Λ U)) ≤
        12 * β * (Λ \ U).card := by
  have hm : Measurable fun z : Region Λ U => (boundaryCopies z : ℝ) := measurable_of_countable _
  have hd := (measurable_readRegion Λ U).comp hg
  rw [Measure.map_map (measurable_readRegion Λ U) hg,
    integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable,
    integral_map hd.aemeasurable hm.aestronglyMeasurable]
  have hF : Measurable fun ω => (boundaryCopies (readRegion Λ U ω) : ℝ) :=
    hm.comp (measurable_readRegion Λ U)
  have h := networkLaw_boundaryCopies hβ Λ U
  rw [← hf.map_eq,integrable_map_measure hF.aestronglyMeasurable hf.measurable.aemeasurable,
    integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable] at h
  have he : (fun ω => (boundaryCopies (readRegion Λ U (g ω)) : ℝ)) =ᵐ[μ]
      fun ω => (boundaryCopies (readRegion Λ U (f ω)) : ℝ) := by
    filter_upwards [hl] with ω hω
    exact congrArg (fun n : ℕ => (n : ℝ)) (boundaryCopies_congr (fun e => hω e.val))
  exact ⟨h.1.congr he.symm,(integral_congr_ae he).trans_le h.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
