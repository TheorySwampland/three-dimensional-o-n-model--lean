module

public import ONModel3D.StatisticalMechanics.Prism.Kernel
public import ONModel3D.StatisticalMechanics.Prism.Adjacent
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Insertion tests for adjacent layers from ising-ii/prism/layer.md,
lines 33–47 and 66–70. The positive interlayer kernel is removed
before comparing the two transformed product tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory LayerChain

variable {N : ℕ+} {S : Finset Site} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def insertion (β : ℝ) (a d : C(Pattern N S, ℝ)) : C(Pattern N S × Pattern N S, ℝ) :=
  ⟨fun p => transform N S β a p.1 * transform N S β d p.2 / kernel N S β p.1 p.2,
    (((transform N S β a).continuous.comp continuous_fst).mul
      ((transform N S β d).continuous.comp continuous_snd)).div
      (kernel N S β).uncurry.continuous fun p => (kernel_pos β p.1 p.2).ne'⟩

theorem insertion_apply (β : ℝ) (a d : C(Pattern N S, ℝ)) (x y : Pattern N S) :
    insertion β a d (x, y) = transform N S β a x * transform N S β d y / kernel N S β x y :=
  rfl

/-- Equality of insertion expectations determines all continuous tests
of the two patterns, including when the individual patterns overlap. -/
theorem integral_eq_of_insertion (hβ : 0 < β)
    (p q : C(SpinConfiguration N, Pattern N S × Pattern N S))
    (h : ∀ a d : C(Pattern N S, ℝ),
      (∫ σ, insertion β a d (p σ) ∂μ.toMeasure) = ∫ σ, insertion β a d (q σ) ∂μ.toMeasure)
    (F : C(Pattern N S × Pattern N S, ℝ)) :
    (∫ σ, F (p σ) ∂μ.toMeasure) = ∫ σ, F (q σ) ∂μ.toMeasure := by
  let K := (kernel N S β).uncurry
  have hK (z) : 0 < K z := kernel_pos β z.1 z.2
  let W : C(Pattern N S × Pattern N S, ℝ) :=
    ⟨fun z => (K z)⁻¹, K.continuous.inv₀ fun z => (hK z).ne'⟩
  let L (r : C(SpinConfiguration N, Pattern N S × Pattern N S)) :=
    reweight μ.toMeasure (W.comp r)
  have hw (r : C(SpinConfiguration N, Pattern N S × Pattern N S)) (σ) : 0 ≤ W.comp r σ :=
    (inv_pos.mpr (hK (r σ))).le
  let J (r : C(SpinConfiguration N, Pattern N S × Pattern N S))
      (a : C(Pattern N S, ℝ) × C(Pattern N S, ℝ)) :=
    ∫ σ, a.1 (r σ).1 * a.2 (r σ).2 ∂L r
  have hj (r : C(SpinConfiguration N, Pattern N S × Pattern N S)) : Continuous (J r) := by
    let f : C(SpinConfiguration N, Pattern N S) := ⟨_, continuous_fst.comp r.continuous⟩
    let g : C(SpinConfiguration N, Pattern N S) := ⟨_, continuous_snd.comp r.continuous⟩
    exact (testIntegral (L r)).continuous.comp
      (((ContinuousMap.compCLM ℝ ℝ f).continuous.comp continuous_fst).mul
       ((ContinuousMap.compCLM ℝ ℝ g).continuous.comp continuous_snd))
  have he (r : C(SpinConfiguration N, Pattern N S × Pattern N S))
      (a d : C(Pattern N S, ℝ)) :
      J r (transform N S β a, transform N S β d) =
        ∫ σ, insertion β a d (r σ) ∂μ.toMeasure := by
    unfold J L
    rw [integral_reweight (hw r)]
    apply integral_congr_ae
    filter_upwards with σ
    exact (div_eq_mul_inv _ _).symm
  have hJ : J p = J q := by
    have hd := denseRange_transform N S hβ
    apply (hd.prodMap hd).equalizer (hj p) (hj q)
    funext a
    exact (he p a.1 a.2).trans ((h a.1 a.2).trans (he q a.1 a.2).symm)
  have heq : (L p).map p = (L q).map q := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro a d
    have hc : Continuous (fun z : Pattern N S × Pattern N S => a z.1 * d z.2) :=
      (a.continuous.comp continuous_fst).mul (d.continuous.comp continuous_snd)
    rw [integral_map p.continuous.aemeasurable hc.aestronglyMeasurable,
      integral_map q.continuous.aemeasurable hc.aestronglyMeasurable]
    exact congrFun hJ (a.toContinuousMap, d.toContinuousMap)
  have hcancel (r : C(SpinConfiguration N, Pattern N S × Pattern N S)) :
      (∫ z, (F * K) z ∂(L r).map r) = ∫ σ, F (r σ) ∂μ.toMeasure := by
    rw [integral_map r.continuous.aemeasurable (F * K).continuous.aestronglyMeasurable]
    unfold L
    rw [integral_reweight (hw r)]
    apply integral_congr_ae
    filter_upwards with σ
    exact mul_inv_cancel_right₀ (hK (r σ)).ne' _
  rw [← hcancel p, ← hcancel q, heq]

theorem translate_eq_of_insertion (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (h : ∀ S : Finset Site, (∀ x ∈ S, x k = 0) → ∀ a d : C(Pattern N S, ℝ),
      (∫ σ, insertion β a d (shiftRead S 0 σ, shiftRead S (Pi.single k 1) σ) ∂μ.toMeasure) =
        ∫ σ, insertion β a d (shiftRead S (Pi.single k 1) σ, shiftRead S (Pi.single k 2) σ)
          ∂μ.toMeasure) :
    translate (Pi.single k 1) μ = μ := by
  refine translate_eq_of_adjacent hβ hg k ?_
  intro S hS F G
  let p (a b : Site) : C(SpinConfiguration N, Pattern N S × Pattern N S) :=
    ⟨fun σ => (shiftRead S a σ, shiftRead S b σ),
      (continuous_shiftRead S a).prodMk (continuous_shiftRead S b)⟩
  exact integral_eq_of_insertion hβ (p 0 (Pi.single k 1)) (p (Pi.single k 1) (Pi.single k 2))
    (h S hS) ⟨fun z => F z.1 * G z.2, (F.continuous.comp continuous_fst).mul
      (G.continuous.comp continuous_snd)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
