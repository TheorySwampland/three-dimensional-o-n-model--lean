module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Forecast

/-! A common entropy optimizer gives a spin-only probability forecast
for each finite output partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy Critical NonGaussian
open Scaling.Equator.Window Ramp
open Ramp.White (same base Sample)
open Scaling.Thermal.Infrared.Panel (by_noise)
open Scaling.Thermal.Infrared.Panel.Coupling (spins)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X d : ℝ} {Y P Z : Finset Site} {U : Ramp.Panel}
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {g : Ω → I} {F : I → Ω → ℝ} {t : Dual.Test Sample}

private theorem measurable_selected (hg : Measurable g) (hf : ∀ i, Measurable (F i)) :
    Measurable (fun σ => F (g σ) σ) := by
  have h (σ : Ω) : F (g σ) σ = ∑ i, mark g i σ * F i σ := by
    classical
    symm
    rw [sum_eq_single (g σ)]
    · simp [mark]
    · intro i _ hi
      simp [mark,Ne.symm hi]
    · simp
  simp_rw [h]
  exact Finset.measurable_fun_sum _ fun i _ => (mark_measurable hg i).mul (hf i)

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem spin_uses (hf : ∀ i, DependsOn (F i) (P : Set Site)) (i : I) :
    Dual.Uses same (truth P) (fun p => F i p.1) :=
  fun _ _ he => hf i fun _j hj => he _ ((mem_truth _ _).mpr hj)

theorem integrate_predict (ν : ProbabilityMeasure Ω) (X : ℝ)
    (hYP : Disjoint Y P) (hg : Measurable g)
    (hf : ∀ i, Measurable (F i)) (hF : ∀ i σ, |F i σ| ≤ 1)
    (hs : ∀ i, DependsOn (F i) (P : Set Site)) :
    (∫ p, (spins Y).predict t (fun p => F (g p.1) p.1) p ∂White.law ν X) =
      ∫ σ, ∑ i, F i σ * planeWeight X Y t g i σ ∂ν.toMeasure := by
  have hm : Measurable (fun p : Sample => F (g p.1) p.1) :=
    (measurable_selected hg hf).comp measurable_fst
  have hb (p : Sample) : |F (g p.1) p.1| ≤ 1 := hF _ _
  have hu : Stress.Fixed.Gap.Report.Test ((spins Y).predict t (fun p => F (g p.1) p.1)) 1 :=
    ⟨(spins Y).measurable_predict t hm,(spins Y).predict_bound t hm hb⟩
  refine (by_noise ν X hu).trans (integral_congr_ae ?_)
  refine .of_forall fun σ => ?_
  have he (p : Sample) :
      (spins Y).predict t (fun p => F (g p.1) p.1) p =
        ∑ i, F i p.1 * probability (spins Y) t (g ∘ Prod.fst) i p :=
    predict_select (spins Y) t (hg.comp measurable_fst) (truth_disjoint hYP.symm) (spin_uses hs) p
  simp_rw [he]
  change (∫ w, ∑ i, F i σ * probability (spins Y) t (g ∘ Prod.fst) i
      (White.record X (σ,w)) ∂White.noise) = _
  have hi (i : I) :
      Integrable (fun w => probability (spins Y) t (g ∘ Prod.fst) i (White.record X (σ,w)))
        White.noise := by
    have hw := ((probability_measurable (spins Y) t (hg.comp measurable_fst) i).comp
      (White.measurable_record X)).comp ((measurable_const (a := σ)).prodMk measurable_id)
    exact integrable_bound hw (.of_forall fun w => probability_bound hg i (White.record X (σ,w)))
  rw [integral_finsetSum (f := fun i w => F i σ *
    probability (spins Y) t (g ∘ Prod.fst) i (White.record X (σ,w))) _
    fun i _ => (hi i).const_mul _]
  simp only [integral_const_mul,planeWeight]

theorem white_score (hν : IsFreeBoundaryState betaChi ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8) :
    ∃ t : Dual.Test Sample, Dual.Uses same ((truth Z ∪ U.read) ∪ truth Y) t.f ∧
      ∀ {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        {g : Ω → I} {F : I → Ω → ℝ},
        Measurable g → DependsOn g (Y : Set Site) →
        (∀ i, Measurable (F i)) → (∀ i σ, |F i σ| ≤ 1) →
        (∀ i, DependsOn (F i) (P : Set Site)) →
        |(∫ σ, F (g σ) σ ∂ν.toMeasure) -
          ∫ σ, ∑ i, F i σ * planeWeight X Y t g i σ ∂ν.toMeasure| ≤ d := by
  have hDis : Disjoint (truth Y) (truth Z ∪ U.read) :=
    disjoint_union_right.mpr ⟨truth_disjoint hYZ,truth_read Y U⟩
  obtain ⟨t,ht,hAll⟩ := white_uniform (spins Y) hν (truth_disjoint hYP) hDis hd hd' hc
  refine ⟨t,ht,fun {I} _ _ _ {g} {F} hg hG hf hF hs => ?_⟩
  let f (p : Sample) := F (g p.1) p.1
  have hm := measurable_selected hg hf
  have hft : Stress.Fixed.Gap.Report.Test f 1 := ⟨hm.comp measurable_fst,fun p => hF _ _⟩
  have hfu : Dual.Uses same ((truth Z ∪ U.read) ∪ truth P ∪ truth Y) f := by
    intro x y he
    have hge : g x.1 = g y.1 := hG fun j hj => he _ (mem_union_right _ ((mem_truth _ _).mpr hj))
    change F (g x.1) x.1 = F (g y.1) y.1
    rw [hge]
    exact hs _ (fun j hj => he _ (mem_union_left _ (mem_union_right _ ((mem_truth _ _).mpr hj))))
  have hz := hAll f hft hfu
  change |(∫ p, F (g p.1) p.1 ∂White.law ν X) -
    ∫ p, (spins Y).predict t (fun p => F (g p.1) p.1) p ∂White.law ν X| ≤ d at hz
  rw [White.spin_integral X ν hm,integrate_predict ν X hYP hg hf hF hs] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
