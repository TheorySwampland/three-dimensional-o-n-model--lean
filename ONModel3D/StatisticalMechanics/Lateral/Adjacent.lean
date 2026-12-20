module

public import ONModel3D.StatisticalMechanics.Prism.Insertion
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Comparing two Gibbs laws by adjacent-layer insertion tests, as in
ising-ii/lateral.md, lines 7–30, and os/vector/surface.md, lines 78–88.
Here the pair of readings is fixed while the underlying law varies. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {S : Finset Site} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_pair_of_insertion (hβ : 0 < β)
    (p : C(SpinConfiguration N, Pattern N S × Pattern N S))
    (h : ∀ a d : C(Pattern N S, ℝ),
      (∫ σ, insertion β a d (p σ) ∂μ.toMeasure) = ∫ σ, insertion β a d (p σ) ∂ν.toMeasure)
    (F : C(Pattern N S × Pattern N S, ℝ)) :
    (∫ σ, F (p σ) ∂μ.toMeasure) = ∫ σ, F (p σ) ∂ν.toMeasure := by
  let K := (kernel N S β).uncurry
  have hK (z) : 0 < K z := kernel_pos β z.1 z.2
  let W : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => (K (p σ))⁻¹, (K.continuous.comp p.continuous).inv₀ fun σ => (hK (p σ)).ne'⟩
  have hw (σ) : 0 ≤ W σ := (inv_pos.mpr (hK (p σ))).le
  let L (ρ : ProbabilityMeasure (SpinConfiguration N)) := reweight ρ.toMeasure W
  let J (ρ : ProbabilityMeasure (SpinConfiguration N))
      (a : C(Pattern N S, ℝ) × C(Pattern N S, ℝ)) :=
    ∫ σ, a.1 (p σ).1 * a.2 (p σ).2 ∂L ρ
  have hj (ρ : ProbabilityMeasure (SpinConfiguration N)) : Continuous (J ρ) := by
    let f : C(SpinConfiguration N, Pattern N S) := ⟨_, continuous_fst.comp p.continuous⟩
    let g : C(SpinConfiguration N, Pattern N S) := ⟨_, continuous_snd.comp p.continuous⟩
    exact (testIntegral (L ρ)).continuous.comp
      (((ContinuousMap.compCLM ℝ ℝ f).continuous.comp continuous_fst).mul
       ((ContinuousMap.compCLM ℝ ℝ g).continuous.comp continuous_snd))
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) (a d : C(Pattern N S, ℝ)) :
      J ρ (transform N S β a, transform N S β d) =
        ∫ σ, insertion β a d (p σ) ∂ρ.toMeasure := by
    unfold J L
    rw [integral_reweight hw]
    exact integral_congr_ae (ae_of_all _ fun _ => (div_eq_mul_inv _ _).symm)
  have hJ : J μ = J ν := by
    have hd := denseRange_transform N S hβ
    apply (hd.prodMap hd).equalizer (hj μ) (hj ν)
    funext a
    exact (he μ a.1 a.2).trans ((h a.1 a.2).trans (he ν a.1 a.2).symm)
  have heq : (L μ).map p = (L ν).map p := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro a d
    have hc : Continuous (fun z : Pattern N S × Pattern N S => a z.1 * d z.2) :=
      (a.continuous.comp continuous_fst).mul (d.continuous.comp continuous_snd)
    rw [integral_map p.continuous.aemeasurable hc.aestronglyMeasurable,
      integral_map p.continuous.aemeasurable hc.aestronglyMeasurable]
    exact congrFun hJ (a.toContinuousMap, d.toContinuousMap)
  have hcancel (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ z, (F * K) z ∂(L ρ).map p) = ∫ σ, F (p σ) ∂ρ.toMeasure := by
    rw [integral_map p.continuous.aemeasurable (F * K).continuous.aestronglyMeasurable]
    unfold L
    rw [integral_reweight hw]
    exact integral_congr_ae (ae_of_all _ fun σ => mul_inv_cancel_right₀ (hK (p σ)).ne' _)
  rw [← hcancel μ, ← hcancel ν, heq]

theorem eq_of_insertion (hβ : 0 < β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (k : Fin 3) (h : ∀ S : Finset Site, (∀ x ∈ S, x k = 0) → ∀ a d : C(Pattern N S, ℝ),
      (∫ σ, insertion β a d (shiftRead S 0 σ, shiftRead S (Pi.single k 1) σ) ∂μ.toMeasure) =
        ∫ σ, insertion β a d (shiftRead S 0 σ, shiftRead S (Pi.single k 1) σ) ∂ν.toMeasure) :
    μ = ν := by
  apply eq_of_two_layers hβ hg hg' k 0
  intro T ht F
  let base (x : Site) := x - Pi.single k (x k)
  let S := T.image base
  have hS : ∀ x ∈ S, x k = 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    simp [base]
  let i (x : ↥T) : ↥S := ⟨base x.val, Finset.mem_image_of_mem base x.property⟩
  let p : C(SpinConfiguration N, Pattern N S × Pattern N S) :=
    ⟨fun σ => (shiftRead S 0 σ, shiftRead S (Pi.single k 1) σ),
      (continuous_shiftRead _ _).prodMk (continuous_shiftRead _ _)⟩
  let read : C(Pattern N S × Pattern N S, Pattern N T) :=
    ⟨fun z x => if x.val k = 0 then z.1 (i x) else z.2 (i x), by
      apply continuous_pi
      intro x
      by_cases hx : x.val k = 0
      · simp only [ite_eq_left hx]
        exact (continuous_apply _).comp continuous_fst
      · simp only [ite_eq_right hx]
        exact (continuous_apply _).comp continuous_snd⟩
  have hr (σ) : (F.comp read) (p σ) = observe F σ := by
    apply congrArg F
    funext x
    have hl : 0 ≤ x.val k ∧ x.val k ≤ 0 + 1 := ht x.property
    by_cases hx : x.val k = 0
    · simp [read, p, shiftRead, i, base, hx]
    · simp [read, p, shiftRead, i, base, show x.val k = 1 by omega]
  simpa only [hr] using integral_pair_of_insertion hβ p (h S hS) (F.comp read)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
