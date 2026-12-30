module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Zone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vector of a source reads its hidden function and its private
change. Together with uniqueness this is a dictionary between vectors
and pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed
open Meet.Reading (Hilbert event measurable_event)
open scoped Classical RealInnerProductSpace ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L} {κ δ : ℝ}

/-- A word reading of a local function, with the letters integrated first. -/
theorem word_split (h : Reported ν p P κ δ) {n : ℕ} {H : (Site → A) → Ω → ℝ} (hH : Local n H)
    (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests p).word S x,h.vector H⟫ =
      ∫ σ, ∫ w, (event S x).indicator (fun _ => (1:ℝ)) w*H w σ ∂(reader P).given σ ∂ν.toMeasure := by
  have hS : MeasurableSet (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))) :=
    measurable_snd (measurable_event S x)
  have hi : Integrable (lift H) (joint (reader P) ν) :=
    memLp_one_iff_integrable.mp (hH.memLp (joint (reader P) ν) 1)
  rw [h.word_vector hH,← integral_indicator hS,joint,Measure.integral_compProd (hi.indicator hS)]
  refine integral_congr_ae (.of_forall fun σ => integral_congr_ae (.of_forall fun w => ?_))
  change (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))).indicator (lift H) (σ,w) =
    (event S x).indicator (fun _ => (1:ℝ)) w*H w σ
  by_cases hw : w ∈ event S x
  · rw [Set.indicator_of_mem hw,one_mul]
    exact Set.indicator_of_mem (s := Prod.snd ⁻¹' event S x) (a := (σ,w)) hw _
  · rw [Set.indicator_of_notMem hw,zero_mul]
    exact Set.indicator_of_notMem (s := Prod.snd ⁻¹' event S x) (a := (σ,w)) hw _

theorem vector_reads (h : Reported ν p P κ δ) {X : Ω → ℝ} {V : Ω → A → ℝ} (hb : Bounded X V)
    (hz : ∀ σ, ∑ a, V σ a = 0) (hX : DependsOn X (box (3*L+1) : Set Site))
    (hV : ∀ a, DependsOn (fun σ => V σ a) (box L : Set Site)) :
    Reads (reader P) ν (h.vector (source P X V)) X V := by
  intro S x
  rw [word_split h (source_centered h.positive h.floor hb hX hV).toLocal]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let I := (event S x).indicator fun _ : Site → A => (1:ℝ)
  let r (a : A) := V σ a/((reader P).read σ 0).mass a
  have hI : DependsOn I (S : Set Site) := event_depends S x
  have hr : DependsOn (fun w : Site → A => r (w 0)) (({0} : Finset Site) : Set Site) := fun w w' e =>
    congrArg r (e 0 (by simp))
  have hIr : DependsOn (fun w => I w*r (w 0)) ((S ∪ {0} : Finset Site) : Set Site) := fun w w' e =>
    congrArg₂ (·*·) (hI fun i hi => e i (by simp [Finset.mem_coe.mp hi])) (hr fun i hi => e i (by
      simp only [coe_singleton,Set.mem_singleton_iff] at hi
      simp [hi]))
  have h₁ : ∫ w, I w*source P X V w σ ∂(reader P).given σ =
      X σ*prob (reader P) S x σ+∫ w, I w*r (w 0) ∂(reader P).given σ := by
    rw [← word_mean (reader P) σ S x,← integral_const_mul,← integral_add
      ((word_integrable hI _).const_mul _) (word_integrable hIr _)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change I w*(X σ+r (w 0)) = X σ*I w+I w*r (w 0)
    ring
  have h₂ : ∫ w, I w*r (w 0) ∂(reader P).given σ = mark (reader P) V S x 0 σ*prob (reader P) S x σ := by
    by_cases h₀ : (0:Site) ∈ S
    · rw [mark,dite_eq_left h₀,← word_mean (reader P) σ S x,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w => ?_)
      change I w*r (w 0) = r (x ⟨0,h₀⟩)*I w
      by_cases hw : w ∈ event S x
      · have h₃ : S.restrict (π := fun _ => A) w = x := hw
        rw [show w 0 = x ⟨0,h₀⟩ from congrFun h₃ ⟨0,h₀⟩,mul_comm]
      · rw [show I w = 0 from Set.indicator_of_notMem hw _,zero_mul,mul_zero]
    · rw [mark,dite_eq_right h₀,zero_mul,zone_mul (reader P) σ
        (Finset.disjoint_singleton_right.mpr h₀) hI hr,letter_mean]
      have h₃ : ∑ a, ((reader P).read σ 0).mass a*r a = 0 := by
        rw [← hz σ]
        exact sum_congr rfl fun a _ => mul_div_cancel₀ _ (((reader P).read σ 0).positive a).ne'
      rw [h₃,mul_zero]
  change ∫ w, I w*source P X V w σ ∂(reader P).given σ = score (reader P) X V S x σ
  rw [h₁,h₂,score]
  ring

omit [Nonempty A] in
/-- Equality of two vectors may be tested on all large boxes. -/
theorem box_ext {q : Letters A} (hq : ∀ S x, 0 < entries q S x) {F G : Hilbert q}
    (h : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : ↥(box N) → A,
      ⟪(Hilbert.tests q).word (box N) x,F⟫ = ⟪(Hilbert.tests q).word (box N) x,G⟫) : F = G := by
  refine word_ext hq fun S x => ?_
  obtain ⟨N,hN,hS⟩ := (h.and (StatisticalMechanics.eventually_subset_box S)).exists
  rw [(Hilbert.tests q).split S (box N) hS x,sum_inner,sum_inner]
  exact sum_congr rfl fun y _ => hN y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
