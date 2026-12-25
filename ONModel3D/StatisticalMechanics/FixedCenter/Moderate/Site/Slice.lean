module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! The law of independent uniform spins whose projections outside the plane are fixed
at the sites of a finite set, moderate.md, section 4. It is a product of one-site laws,
and `look` is a quotient of two integrals against it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

section Pair

variable {I X Y Z : Type} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Sitewise maps of two independent product laws. -/
theorem preserving_pair {μ : I → Measure X} {ν : I → Measure Y} {ρ : I → Measure Z}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ρ i)] {f : I → X × Y → Z}
    (hf : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving (fun q : (I → X) × (I → Y) => fun i => f i (q.1 i, q.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi ρ) :=
  (measurePreserving_pi _ ρ hf).comp
    ((measurePreserving_arrowProdEquivProdArrow X Y I μ ν).symm _)

end Pair

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  (S : Finset I) (σ : I → Spin N)

/-- The law of one spin. At the sites of `S` its projection outside the plane is fixed. -/
def siteLaw (i : I) : Measure (Spin N) :=
  if i ∈ S then XY.uniform.map (fun x => joinSpin hab (spinProj a b (σ i), x)) else sphereLaw N

theorem continuous_join (u : Disc a b) : Continuous fun x : Circle => joinSpin hab (u, x) :=
  (continuous_joinSpin hab).comp (continuous_const.prodMk continuous_id)

instance (i : I) : IsProbabilityMeasure (siteLaw hab S σ i) := by
  unfold siteLaw
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff
      (continuous_join hab _).measurable.aemeasurable).mpr inferInstance
  · infer_instance

/-- Independent spins with fixed projections at the sites of `S`. -/
def sliceLaw : Measure (I → Spin N) := Measure.pi (siteLaw hab S σ)

instance : IsProbabilityMeasure (sliceLaw hab S σ) := by
  unfold sliceLaw
  infer_instance

omit [Fintype I] in
theorem siteLaw_of_notMem {i : I} (hi : i ∉ S) : siteLaw hab S σ i = sphereLaw N := ite_eq_right hi

theorem graft_preserving :
    MeasurePreserving (fun q : (I → Spin N) × (I → Circle) => graft hab S σ q.1 q.2)
      ((prior I N).prod (XY.product I)) (sliceLaw hab S σ) := by
  refine preserving_pair (f := fun i q => if i ∈ S then joinSpin hab (spinProj a b (σ i), q.2)
    else q.1) fun i => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, siteLaw]
    exact ((continuous_join hab _).measurable.measurePreserving _).comp measurePreserving_snd
  · simp only [hi, ite_false, siteLaw]
    exact measurePreserving_fst

/-- The conditional mean as a quotient of two integrals. -/
theorem look_eq {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    look hab H F S σ = (∫ τ, F τ * Real.exp (H τ) ∂sliceLaw hab S σ) /
      ∫ τ, Real.exp (H τ) ∂sliceLaw hab S σ := by
  have h (G : (I → Spin N) → ℝ) (hG : Continuous G) :
      ∫ q, G (graft hab S σ q.1 q.2) ∂(prior I N).prod (XY.product I) =
        ∫ τ, G τ ∂sliceLaw hab S σ := by
    rw [← (graft_preserving hab S σ).map_eq]
    exact (integral_map (graft_preserving hab S σ).measurable.aemeasurable
      hG.aestronglyMeasurable).symm
  exact congrArg₂ (· / ·) (h (fun τ => F τ * Real.exp (H τ)) (hF.mul hH.rexp))
    (h (fun τ => Real.exp (H τ)) hH.rexp)

theorem slice_integrable {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Integrable F (sliceLaw hab S σ) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Draw one spin again. -/
theorem integral_resample (v : I) {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, F τ ∂sliceLaw hab S σ =
      ∫ τ, ∫ t, F (Function.update τ v t) ∂siteLaw hab S σ v ∂sliceLaw hab S σ := by
  have h : MeasurePreserving (fun q : (I → Spin N) × (I → Spin N) =>
      fun i => if i = v then q.2 i else q.1 i)
      ((sliceLaw hab S σ).prod (sliceLaw hab S σ)) (sliceLaw hab S σ) := by
    refine preserving_pair (f := fun i q => if i = v then q.2 else q.1) fun i => ?_
    by_cases hi : i = v
    · simp only [hi, ite_true]
      exact measurePreserving_snd
    · simp only [hi, ite_false]
      exact measurePreserving_fst
  have hu : (fun q : (I → Spin N) × (I → Spin N) => fun i => if i = v then q.2 i else q.1 i) =
      fun q => Function.update q.1 v (q.2 v) := by
    funext q i
    by_cases hi : i = v
    · subst hi
      simp
    · simp [hi]
  rw [hu] at h
  have hc : Continuous fun q : (I → Spin N) × (I → Spin N) => F (Function.update q.1 v (q.2 v)) :=
    hF.comp (continuous_fst.update v ((continuous_apply v).comp continuous_snd))
  have hj : Continuous fun q : (I → Spin N) × Spin N => F (Function.update q.1 v q.2) :=
    hF.comp (continuous_fst.update v continuous_snd)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]
  refine (integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have he : MeasurePreserving (Function.eval v) (sliceLaw hab S σ) (siteLaw hab S σ v) :=
    measurePreserving_eval _ v
  have ht : Continuous fun t : Spin N => F (Function.update τ v t) :=
    hj.comp (continuous_const.prodMk continuous_id)
  rw [← he.map_eq]
  exact (integral_map he.measurable.aemeasurable ht.aestronglyMeasurable).symm

/-- Turn all spins in the plane by independent uniform angles. -/
theorem integral_place {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, F τ ∂sliceLaw hab S σ =
      ∫ τ, ∫ x, F (Large.Plane.place hab τ x) ∂XY.product I ∂sliceLaw hab S σ := by
  have h : MeasurePreserving (fun q : (I → Spin N) × (I → Circle) => Large.Plane.place hab q.1 q.2)
      ((sliceLaw hab S σ).prod (XY.product I)) (sliceLaw hab S σ) := by
    refine preserving_pair (f := fun _ q => joinSpin hab (spinProj a b q.1, q.2)) fun i => ?_
    have hc : Continuous fun q : Spin N × Circle => joinSpin hab (spinProj a b q.1, q.2) :=
      (continuous_joinSpin hab).comp
        (((continuous_spinProj a b).comp continuous_fst).prodMk continuous_snd)
    by_cases hi : i ∈ S
    · have hj := (continuous_join hab (spinProj a b (σ i))).measurable.measurePreserving XY.uniform
      refine ⟨hc.measurable, ?_⟩
      have hs := hj.prod (MeasurePreserving.id XY.uniform)
      simp only [siteLaw, hi, ite_true]
      rw [← hs.map_eq, Measure.map_map hc.measurable hs.measurable]
      have he : (fun q : Spin N × Circle => joinSpin hab (spinProj a b q.1, q.2)) ∘
          Prod.map (fun x : Circle => joinSpin hab (spinProj a b (σ i), x)) id =
            (fun x : Circle => joinSpin hab (spinProj a b (σ i), x)) ∘ Prod.snd := by
        funext q
        simp
      rw [he]
      exact (hj.comp measurePreserving_snd).map_eq
    · simp only [siteLaw, hi, ite_false]
      exact (joinSpin_preserving hab).comp
        ((spinProj_preserving hab).prod (MeasurePreserving.id XY.uniform))
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]
  exact integral_prod _ ((hF.comp
    (Large.Plane.continuous_place hab)).integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
