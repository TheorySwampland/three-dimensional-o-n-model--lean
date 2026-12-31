module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Short

/-! The posterior identity holds on one full-measure set for the
entire unit ball of local tests. Charge two on the exceptional set
to obtain a pointwise comparison without changing the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

open StatisticalMechanics NonGaussian Carrier
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Mesh.Root
open Block (index region tile collar)
open Recovery.Letter (Word Sensor)
open Shield.Raw (Evidence Weight)
local notation "Ω" => SpinConfiguration 2
open Reflect.Trial (key)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t n : ℕ} {P : Sensor A 0 L} {Λ : Finset Site}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ] {w : Weight Λ (Word A R)} {E : ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
private theorem mean (q : Word A R × Ω) (T : Finset Site) {i : Site}
    (hi : tile 0 L i ⊆ Λ) {f : Ω → ℝ} (hf : Check f 1) (hd : DependsOn f (tile 0 L i : Set Site)) :
    (∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) = ∫ z, f (setup z).2 ∂row P Λ T q := by
  have hm : Measurable (fun z : Tape A R Λ => f (setup z).2) := hf.1.comp setup_measurable.snd
  have hr : Measurable (fun τ => record Λ (q.1,τ)) := (record_measurable _).comp measurable_prodMk_left
  rw [row,integral_map hr.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun ξ => (recovered hi hd (q.1,ξ)).symm)

theorem shielded [MeasurableSpace.CountableOrCountablyGenerated (Tape A R Λ) (Tape A R Λ)]
    (hc : ∀ T ⊆ box R, Covers L Λ T) (ht : ∀ i ∈ box n, tile 0 L i ⊆ Λ)
    (hs : Stationary P μ) (hw : μ.map (record Λ) = w.law)
    (hp : ∀ i ∈ box n, ∀ T ⊆ box R, i ∈ T →
      Priced w (evidence A R L Λ T) (short A R L t i (T ∩ Trace.window t i)) (target L i) E) :
    Shielded P μ t n E := by
  intro i hi
  refine ⟨prediction w L t i,?_⟩
  intro T hT hv
  obtain ⟨Z,⟨C,hz⟩,hm,hp⟩ := hp i hi T hT hv
  have he := identification (hc T hT) hT hs hw
  obtain ⟨s,hsub,hms,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  refine ⟨s.piecewise (fun _ => 2) (Z ∘ record Λ),⟨max 2 C,?_,?_⟩,?_,?_⟩
  · exact measurable_const.piecewise hms (hz.1.comp (record_measurable Λ))
  · intro q
    by_cases h : q ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ h,abs_of_pos zero_lt_two]
      exact le_max_left _ _
    rw [Set.piecewise_eq_of_notMem _ _ _ h]
    exact (hz.2 _).trans (le_max_right _ _)
  · rw [← hw,integral_map (record_measurable Λ).aemeasurable hz.1.aestronglyMeasurable] at hm
    refine Eq.trans_le (integral_congr_ae ?_) hm
    filter_upwards [ae_iff.mpr (show μ {q | ¬ q ∉ s} = 0 by simpa using hnull)] with q hq
    exact Set.piecewise_eq_of_notMem _ _ _ hq
  intro q f hf hd
  rw [prediction_key]
  unfold prediction
  have hg : Check (fun z : Tape A R Λ => f (setup z).2) 1 := hf.comp setup_measurable.snd
  by_cases h : q ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ h]
    exact (abs_sub _ _).trans ((add_le_add (hf.mean _) (hg.mean _)).trans (by norm_num))
  have hq : row P Λ T q = w.posterior (evidence A R L Λ T) (record Λ q) := by
    by_contra hn
    exact h (hsub hn)
  rw [Set.piecewise_eq_of_notMem _ _ _ h,mean q T (ht i hi) hf hd,hq]
  have hb := compare_abs (hp (record Λ q)) zero_lt_one hg (target_reads hd)
  rw [mul_one,mul_div_cancel₀ _ two_ne_zero] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
