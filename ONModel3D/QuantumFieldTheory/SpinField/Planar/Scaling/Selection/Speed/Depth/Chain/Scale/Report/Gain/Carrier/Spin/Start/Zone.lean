module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Letter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For fixed spins, functions of letters in disjoint regions are
independent. Every admissible pair of a hidden function and a private
change is read by a letter vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed
open Meet.Reading (Hilbert event measurable_event)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open scoped Classical RealInnerProductSpace ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem read_word {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    ∃ g : (↥V → A) → ℝ, ∀ w, f w = g (V.restrict w) := by
  let a₀ : A := Classical.choice inferInstance
  refine ⟨fun y => f fun i => if h : i ∈ V then y ⟨i,h⟩ else a₀,fun w => hf fun i hi => ?_⟩
  change w i = if h : i ∈ V then V.restrict w ⟨i,h⟩ else a₀
  rw [dite_eq_left (Finset.mem_coe.mp hi)]
  rfl

theorem word_measurable {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    Measurable f := by
  obtain ⟨g,hg⟩ := read_word hf
  rw [show f = g ∘ V.restrict from funext hg]
  exact (measurable_of_countable g).comp (measurable_restrict V)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem word_bounded {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    ∃ B, ∀ w, |f w| ≤ B := by
  obtain ⟨g,hg⟩ := read_word hf
  refine ⟨∑ y, |g y|,fun w => ?_⟩
  rw [hg]
  exact single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) (mem_univ _)

theorem word_integrable {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site))
    (μ : Measure (Site → A)) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨B,hB⟩ := word_bounded hf
  exact (integrable_const B).mono' (word_measurable hf).aestronglyMeasurable (.of_forall hB)

variable (U : Sensor Ω A) (σ : Ω)

omit [MeasurableSingletonClass A] [Nonempty A] in
private theorem independent : iIndepFun (fun i (y : Site → A) => y i) (U.given σ) := by
  have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read σ i).mass) :=
    finiteLaw_probability (fun a => ((U.read σ i).positive a).le) (U.read σ i).total
  exact iIndepFun_infinitePi (P := fun i => finiteLaw (U.read σ i).mass)
    (X := fun _ => id) (fun _ => measurable_id)

theorem zone_mul {V W : Finset Site} (hd : Disjoint V W) {f g : (Site → A) → ℝ}
    (hf : DependsOn f (V : Set Site)) (hg : DependsOn g (W : Set Site)) :
    ∫ w, f w*g w ∂U.given σ = (∫ w, f w ∂U.given σ)*∫ w, g w ∂U.given σ := by
  obtain ⟨f',hf'⟩ := read_word hf
  obtain ⟨g',hg'⟩ := read_word hg
  have h := (independent U σ).indepFun_finset V W hd fun i => measurable_pi_apply i
  have h₁ := h.comp (measurable_of_countable f') (measurable_of_countable g')
  have h₂ := h₁.integral_mul_eq_mul_integral
    (by rw [show f' ∘ (fun (w : Site → A) (i : ↥V) => w i) = f from (funext hf').symm]
        exact (word_measurable hf).aestronglyMeasurable)
    (by rw [show g' ∘ (fun (w : Site → A) (i : ↥W) => w i) = g from (funext hg').symm]
        exact (word_measurable hg).aestronglyMeasurable)
  rw [show f = f' ∘ (fun (w : Site → A) (i : ↥V) => w i) from funext hf',
    show g = g' ∘ (fun (w : Site → A) (i : ↥W) => w i) from funext hg']
  exact h₂

theorem zone_prod {I : Type*} (J : Finset I) {V : I → Finset Site} {f : I → (Site → A) → ℝ}
    (hd : (J : Set I).PairwiseDisjoint V) (hf : ∀ i ∈ J, DependsOn (f i) (V i : Set Site)) :
    DependsOn (fun w => ∏ i ∈ J, f i w) (J.biUnion V : Set Site) ∧
      ∫ w, ∏ i ∈ J, f i w ∂U.given σ = ∏ i ∈ J, ∫ w, f i w ∂U.given σ := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => rfl,by simp⟩
  | insert i J hi ih =>
    have hd' : (J : Set I).PairwiseDisjoint V := hd.subset (by simp)
    obtain ⟨h₁,h₂⟩ := ih hd' fun j hj => hf j (mem_insert_of_mem hj)
    have hi' := hf i (mem_insert_self i J)
    have hsep : Disjoint (V i) (J.biUnion V) := (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hd (mem_insert_self i J) (mem_insert_of_mem hj) fun e => hi (e ▸ hj)
    refine ⟨fun w w' h => prod_congr rfl fun j hj => hf j hj fun x hx => h x ?_,?_⟩
    · exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨j,hj,hx⟩)
    · simp only [prod_insert hi]
      rw [zone_mul U σ hsep hi' h₁,h₂]

omit [Nonempty A] in
theorem letter_mean (i : Site) (f : A → ℝ) :
    ∫ w, f (w i) ∂U.given σ = ∑ a, (U.read σ i).mass a*f a := by
  have h (j : Site) : IsProbabilityMeasure (finiteLaw (U.read σ j).mass) :=
    finiteLaw_probability (fun a => ((U.read σ j).positive a).le) (U.read σ j).total
  have h₁ : (U.given σ).map (fun w : Site → A => w i) = finiteLaw (U.read σ i).mass :=
    Measure.infinitePi_map_eval (fun j => finiteLaw (U.read σ j).mass) i
  have h₂ := integral_map (μ := U.given σ) (φ := fun w : Site → A => w i) (f := f)
    (measurable_pi_apply i).aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [← h₂,h₁,integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun a _ => ?_
  have h₃ : (finiteLaw (U.read σ i).mass).real {a} = (U.read σ i).mass a := by
    rw [measureReal_def]
    simp [finiteLaw,Set.indicator,((U.read σ i).positive a).le]
  rw [h₃,smul_eq_mul]

omit [Nonempty A] in
theorem word_mean (S : Finset Site) (x : ↥S → A) :
    ∫ w, (event S x).indicator (fun _ => (1:ℝ)) w ∂U.given σ = prob U S x σ := by
  rw [integral_indicator (measurable_event S x),integral_const,smul_eq_mul,mul_one,
    measureReal_restrict_apply_univ,measureReal_def]
  exact (congrArg ENNReal.toReal (U.given_cylinder σ S x)).trans
    (ENNReal.toReal_ofReal (prob_nonneg U S x σ))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem event_depends (S : Finset Site) (x : ↥S → A) :
    DependsOn ((event S x).indicator fun _ => (1:ℝ)) (S : Set Site) := by
  intro w w' h
  have he : S.restrict (π := fun _ => A) w = S.restrict w' := funext fun i => h i.val i.property
  have hm : (w ∈ event S x) ↔ w' ∈ event S x := by
    change S.restrict w = x ↔ S.restrict w' = x
    rw [he]
  by_cases hw : w ∈ event S x
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem (hm.mp hw)]
  · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem (mt hm.mpr hw)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
