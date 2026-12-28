module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Event
import Mathlib.Tactic.Ring

/-! Conditional independence on a finite report table is stable
under convergence of the joint masses. A zero-mass report contributes
at most its row mass, so the proof does not require strictly positive
limiting probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (error)
open scoped ProbabilityTheory Topology

variable {Ω U V Y E : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace E]

private theorem finite_set {P : ℕ → Measure E} [∀ i, IsFiniteMeasure (P i)]
    {Q : Measure E} [IsFiniteMeasure Q] [Finite E] [MeasurableSingletonClass E]
    (ht : ∀ p : E, Tendsto (fun i => (P i).real {p}) atTop (𝓝 (Q.real {p}))) (s : Set E) :
    Tendsto (fun i => (P i).real s) atTop (𝓝 (Q.real s)) := by
  classical
  have h := tendsto_finsetSum (Set.toFinite s).toFinset fun p _ => ht p
  simpa only [sum_measureReal_singleton, Set.Finite.coe_toFinset] using h

variable [MeasurableSingletonClass Y]

private theorem mass (ρ : Measure Y) [IsFiniteMeasure ρ] (K : Kernel Y E) [IsMarkovKernel K]
    (y : Y) {s : Set E} (hs : MeasurableSet s) :
    (ρ ⊗ₘ K).real ({y} ×ˢ s) = (K y).real s * ρ.real {y} := by
  rw [measureReal_def, Measure.compProd_apply_prod (measurableSet_singleton _) hs,
    lintegral_singleton, ENNReal.toReal_mul]
  rfl

variable [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V] [Nonempty V]

private theorem balance (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (y : Y) (u : U) (v : V) :
    let P := observed μ x z R
    let Q := separate μ x z R
    let a := P.real ({y} ×ˢ Set.univ)
    Q.real {(y,u,v)} ≤ a ∧ Q.real {(y,u,v)} * a =
      P.real ({y} ×ˢ ({u} ×ˢ Set.univ)) * P.real ({y} ×ˢ (Set.univ ×ˢ {v})) := by
  have hm := hR.prodMk (hx.prodMk hz)
  have hy : (observed μ x z R).real ({y} ×ˢ Set.univ) = (μ.map R).real {y} := by
    rw [observed, map_measureReal_apply hm (by measurability),
      map_measureReal_apply hR (measurableSet_singleton _)]
    congr 1
    ext
    simp
  have hl : (observed μ x z R).real ({y} ×ˢ ({u} ×ˢ Set.univ)) =
      (μ.map R ⊗ₘ condDistrib x R μ).real ({y} ×ˢ {u}) := by
    rw [compProd_map_condDistrib hR.aemeasurable hx.aemeasurable,
      observed, map_measureReal_apply hm (by measurability),
      map_measureReal_apply (hR.prodMk hx) (by measurability)]
    congr 1
    ext
    simp
  have hr : (observed μ x z R).real ({y} ×ˢ (Set.univ ×ˢ {v})) =
      (μ.map R ⊗ₘ condDistrib z R μ).real ({y} ×ˢ {v}) := by
    rw [compProd_map_condDistrib hR.aemeasurable hz.aemeasurable,
      observed, map_measureReal_apply hm (by measurability),
      map_measureReal_apply (hR.prodMk hz) (by measurability)]
    congr 1
    ext
    simp
  dsimp only
  rw [hy,hl,hr, separate, ← Set.singleton_prod_singleton,
    mass _ _ _ (measurableSet_singleton _), mass _ _ _ (measurableSet_singleton _),
    mass _ _ _ (measurableSet_singleton _)]
  refine ⟨mul_le_of_le_one_left measureReal_nonneg measureReal_le_one, ?_⟩
  rw [Kernel.prod_apply, ← Set.singleton_prod_singleton, measureReal_prod_prod]
  ring

private theorem quotient {a b c q : ℕ → ℝ} {A B C Q : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hq : ∀ i, 0 ≤ q i)
    (hi : ∀ i, q i ≤ a i ∧ q i * a i = b i * c i)
    (hQ : 0 ≤ Q) (h : Q ≤ A ∧ Q * A = B * C) : Tendsto q atTop (𝓝 Q) := by
  rcases (hQ.trans h.1).eq_or_lt with he | hp
  · have hz : Q = 0 := le_antisymm (h.1.trans_eq he.symm) hQ
    rw [hz]
    rw [← he] at ha
    exact squeeze_zero hq (fun i => (hi i).1) ha
  · rw [show Q = B*C/A from (eq_div_iff hp.ne').mpr h.2]
    refine ((hb.mul hc).div ha hp.ne').congr' ?_
    filter_upwards [ha.eventually_ne hp.ne'] with i hu
    exact ((eq_div_iff hu).mpr (hi i).2).symm

/-- Pass a uniform bound on the conditional variation to a limit of
finite joint distributions. The original sample spaces may vary. -/
theorem finite_limit [Finite U] [Finite V] [Finite Y]
    {Ω' : ℕ → Type} [∀ i, MeasurableSpace (Ω' i)]
    {μ' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (μ' i)]
    {x' : ∀ i, Ω' i → U} {z' : ∀ i, Ω' i → V} {R' : ∀ i, Ω' i → Y}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (hf : ∀ i, Measurable (x' i) ∧ Measurable (z' i) ∧ Measurable (R' i))
    (ht : ∀ p : Y × U × V,
      Tendsto (fun i => (observed (μ' i) (x' i) (z' i) (R' i)).real {p}) atTop
        (𝓝 ((observed μ x z R).real {p})))
    {D : ℝ} (hd : ∀ᶠ i in atTop, error (μ' i) (x' i) (z' i) (R' i) ≤ D) :
    error μ x z R ≤ D := by
  let P := fun i => observed (μ' i) (x' i) (z' i) (R' i)
  let Q := fun i => separate (μ' i) (x' i) (z' i) (R' i)
  have : ∀ i, IsFiniteMeasure (P i) := by intro i; unfold P observed; infer_instance
  have : ∀ i, IsFiniteMeasure (Q i) := by intro i; unfold Q separate; infer_instance
  have : IsFiniteMeasure (observed μ x z R) := by unfold observed; infer_instance
  have : IsFiniteMeasure (separate μ x z R) := by unfold separate; infer_instance
  have hp := finite_set (P := P) ht
  have hq (p : Y × U × V) : Tendsto (fun i => (Q i).real {p}) atTop
      (𝓝 ((separate μ x z R).real {p})) := by
    obtain ⟨y,u,v⟩ := p
    exact quotient (hp ({y} ×ˢ Set.univ)) (hp ({y} ×ˢ ({u} ×ˢ Set.univ)))
      (hp ({y} ×ˢ (Set.univ ×ˢ {v}))) (fun _ => measureReal_nonneg)
      (fun i => balance (μ' i) (hf i).1 (hf i).2.1 (hf i).2.2 y u v)
      measureReal_nonneg (balance μ hx hz hR y u v)
  obtain ⟨s,hs,he⟩ := witness μ hx hz hR
  rw [he]
  refine le_of_tendsto ((hp s).sub (finite_set (P := Q) hq s)) ?_
  filter_upwards [hd] with i hi
  exact (difference_le (μ' i) (hf i).1 (hf i).2.1 (hf i).2.2 hs).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
