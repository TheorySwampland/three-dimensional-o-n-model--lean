module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Outer
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# From products of functions to the joint law

A bound on all product events passes to every event of the product space,
since the product measure is the largest one with the given values on
boxes. The spins outside a region are reset to a fixed value.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

/-- A bound on boxes is a bound of measures. -/
theorem pi_bound {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    {J : Measure (∀ i, α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] {K : ℝ≥0∞}
    (hK : K ≠ 0) (hK' : K ≠ ⊤)
    (h : ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) →
      J (Set.univ.pi s) ≤ K * ∏ i, μ i (s i)) : J ≤ K • Measure.pi μ := by
  have hle : (K⁻¹ • J).toOuterMeasure ≤ OuterMeasure.pi fun i => (μ i).toOuterMeasure := by
    refine OuterMeasure.le_pi.mpr fun s _ => ?_
    have hs := h (fun i => toMeasurable (μ i) (s i)) fun i => measurableSet_toMeasurable _ _
    simp only [measure_toMeasurable] at hs
    change K⁻¹ * J (Set.univ.pi s) ≤ ∏ i, μ i (s i)
    have h₀ : J (Set.univ.pi s) ≤ J (Set.univ.pi fun i => toMeasurable (μ i) (s i)) :=
      measure_mono (Set.pi_mono fun i _ => subset_toMeasurable (μ i) (s i))
    refine (mul_le_mul_right h₀ K⁻¹).trans ?_
    refine (mul_le_mul_right hs K⁻¹).trans_eq ?_
    rw [← mul_assoc, ENNReal.inv_mul_cancel hK hK', one_mul]
  have hQ : Measure.pi μ = (OuterMeasure.pi fun i => (μ i).toOuterMeasure).toMeasure
      (Measure.pi_caratheodory μ) := Measure.pi_eq fun s hs => by
    rw [toMeasure_apply _ _ (MeasurableSet.univ_pi hs)]
    refine le_antisymm (OuterMeasure.pi_pi_le _ _) ?_
    have hp : (Measure.pi μ).toOuterMeasure ≤ OuterMeasure.pi fun i => (μ i).toOuterMeasure :=
      OuterMeasure.le_pi.mpr fun t _ => (Measure.pi_pi μ t).le
    exact (Measure.pi_pi μ s).ge.trans (hp (Set.univ.pi s))
  refine Measure.le_iff.mpr fun s hs => ?_
  have h₁ : K⁻¹ * J s ≤ Measure.pi μ s := by
    rw [hQ, toMeasure_apply _ _ hs]
    exact hle s
  rw [smul_apply, smul_eq_mul]
  calc
    J s = K * (K⁻¹ * J s) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hK hK', one_mul]
    _ ≤ _ := mul_le_mul_right h₁ K

/-- The same statement for two variables in one space. -/
theorem prod_bound {X : Type} [MeasurableSpace X] {J : Measure (X × X)} {μ ρ : Measure X}
    [SigmaFinite μ] [SigmaFinite ρ] {K : ℝ≥0∞} (hK : K ≠ 0) (hK' : K ≠ ⊤)
    (h : ∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      J (s ×ˢ t) ≤ K * (μ s * ρ t)) : J ≤ K • μ.prod ρ := by
  let α : Fin 2 → Measure X := ![μ, ρ]
  have hα : ∀ i, SigmaFinite (α i) := by
    intro i
    fin_cases i
    · exact ‹SigmaFinite μ›
    · exact ‹SigmaFinite ρ›
  let e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => X
  have hm := measurePreserving_piFinTwo α
  have hle : J.map e.symm ≤ K • Measure.pi α := by
    refine pi_bound hK hK' fun s hs => ?_
    rw [e.symm.map_apply]
    have hp : e.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_prod]
      rfl
    rw [hp, Fin.prod_univ_two]
    exact h _ _ (hs 0) (hs 1)
  have h₁ := Measure.map_mono hle e.measurable
  rw [Measure.map_smul, hm.map_eq, Measure.map_map e.measurable e.symm.measurable,
    e.self_comp_symm, Measure.map_id] at h₁
  · exact h₁
  · exact e.measurable.aemeasurable

theorem reset_eq {S : Set Site} {F : Observable} (hF : DependsOn F S)
    (σ : SpinConfiguration 2) : F (reset S σ) = F σ :=
  hF fun x hx => by simp only [reset, hx, ite_true]

theorem reset_measurable (S : Set Site) : Measurable (reset S) := (reset_continuous S).measurable

/-- The law of the spins in S, the others being reset. -/
def seenLaw (S : Set Site) (P : ProbabilityMeasure (SpinConfiguration 2)) :
    Measure (SpinConfiguration 2) := P.toMeasure.map (reset S)

instance (S : Set Site) (P : ProbabilityMeasure (SpinConfiguration 2)) :
    IsProbabilityMeasure (seenLaw S P) :=
  (Measure.isProbabilityMeasure_map_iff (reset_measurable S).aemeasurable).mpr inferInstance

/-- The joint law of an outside and of a moved inside. -/
def jointLaw (S T : Set Site) (f : SpinConfiguration 2 → SpinConfiguration 2)
    (P : ProbabilityMeasure (SpinConfiguration 2)) :
    Measure (SpinConfiguration 2 × SpinConfiguration 2) :=
  P.toMeasure.map fun σ => (reset T σ, reset S (f σ))

theorem joint_measurable (S T : Set Site) {f : SpinConfiguration 2 → SpinConfiguration 2}
    (hf : Measurable f) : Measurable fun σ => (reset T σ, reset S (f σ)) :=
  (reset_measurable T).prodMk ((reset_measurable S).comp hf)

theorem jointLaw_probability (S T : Set Site) {f : SpinConfiguration 2 → SpinConfiguration 2}
    (hf : Measurable f) (P : ProbabilityMeasure (SpinConfiguration 2)) :
    IsProbabilityMeasure (jointLaw S T f P) :=
  (Measure.isProbabilityMeasure_map_iff (joint_measurable S T hf).aemeasurable).mpr inferInstance

/-- A bound for products of functions is a bound of the joint law. -/
theorem jointLaw_le {S T : Set Site} {f : SpinConfiguration 2 → SpinConfiguration 2}
    (hf : Measurable f) {P μ ρ : ProbabilityMeasure (SpinConfiguration 2)} {K : ℝ} (hK : 0 < K)
    (h : ∀ F H : Observable, IsBoundedObservable F → IsBoundedObservable H → DependsOn F S →
      DependsOn H T → (∫ σ, |F (f σ)| * |H σ| ∂P.toMeasure) ≤
        K * ((∫ σ, |F σ| ∂ρ.toMeasure) * ∫ σ, |H σ| ∂μ.toMeasure)) :
    jointLaw S T f P ≤ ENNReal.ofReal K • (seenLaw T μ).prod (seenLaw S ρ) := by
  refine prod_bound (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top fun s t hs ht => ?_
  let F : Observable := (reset S ⁻¹' t).indicator fun _ => 1
  let H : Observable := (reset T ⁻¹' s).indicator fun _ => 1
  have mF := reset_measurable S ht
  have mH := reset_measurable T hs
  have unit (A : Set (SpinConfiguration 2)) (σ : SpinConfiguration 2) :
      |A.indicator (fun _ => (1 : ℝ)) σ| = A.indicator (fun _ => 1) σ :=
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) σ)
  have bound (A : Set (SpinConfiguration 2)) (σ : SpinConfiguration 2) :
      |A.indicator (fun _ => (1 : ℝ)) σ| ≤ 1 := by
    rw [unit]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) σ
  have dep (U : Set Site) (A : Set (SpinConfiguration 2)) :
      DependsOn ((reset U ⁻¹' A).indicator fun _ => (1 : ℝ)) U := by
    intro σ τ he
    have hr : (σ ∈ reset U ⁻¹' A) = (τ ∈ reset U ⁻¹' A) :=
      congrArg (· ∈ A) (reset_depends U he)
    by_cases hm : σ ∈ reset U ⁻¹' A
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hr.mp hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h => hm (hr.mpr h)]
  have he := h F H ⟨measurable_const.indicator mF, 1, bound _⟩
    ⟨measurable_const.indicator mH, 1, bound _⟩ (dep S t) (dep T s)
  simp only [F, H, unit] at he
  have int (Q : ProbabilityMeasure (SpinConfiguration 2)) {A : Set (SpinConfiguration 2)}
      (hA : MeasurableSet A) :
      ∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂Q.toMeasure = (Q.toMeasure A).toReal := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rfl
  rw [int ρ mF, int μ mH] at he
  have hj : ∫ σ, (reset S ⁻¹' t).indicator (fun _ => (1 : ℝ)) (f σ) *
      (reset T ⁻¹' s).indicator (fun _ => 1) σ ∂P.toMeasure =
        (jointLaw S T f P (s ×ˢ t)).toReal := by
    rw [jointLaw, Measure.map_apply (joint_measurable S T hf) (hs.prod ht),
      ← int P (joint_measurable S T hf (hs.prod ht))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases h₁ : reset T σ ∈ s <;> by_cases h₂ : reset S (f σ) ∈ t <;>
      simp [Set.indicator, h₁, h₂]
  rw [hj] at he
  have := jointLaw_probability S T hf P
  rw [← ENNReal.ofReal_toReal (measure_ne_top (jointLaw S T f P) (s ×ˢ t)), seenLaw, seenLaw,
    Measure.map_apply (reset_measurable T) hs, Measure.map_apply (reset_measurable S) ht,
    ← ENNReal.ofReal_toReal (measure_ne_top μ.toMeasure (reset T ⁻¹' s)),
    ← ENNReal.ofReal_toReal (measure_ne_top ρ.toMeasure (reset S ⁻¹' t)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal (he.trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
