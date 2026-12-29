module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Ring

/-! Integrating out one conditional coordinate with a bounded weight on both
sides is a bounded operator on complex square-integrable functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {S A Z : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Z]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {κ : Kernel S A} [IsMarkovKernel κ]
    {M : Measure Z} [IsProbabilityMeasure M] {e : S × A → Z} {p : Z → S}

omit [IsProbabilityMeasure M] in
private theorem set_preserving {N : Measure (S × A)} (he : MeasurePreserving e N M) {g : Z → ℂ}
    (hg : AEStronglyMeasurable g M) {s : Set Z} (hs : MeasurableSet s) :
    ∫ z in s, g z ∂M = ∫ y in e ⁻¹' s, g (e y) ∂N := by
  rw [← he.map_eq] at hg ⊢
  exact setIntegral_map hs hg he.measurable.aemeasurable

/-- The coordinates of the base point and of the integrated variable are
given by e, and p forgets the integrated variable. -/
theorem exists_average (he : MeasurePreserving e (ρ.compProd κ) M) (hp : Measurable p)
    (hpe : ∀ x a, p (e (x, a)) = x) {w : Z → ℝ} (hw : Measurable w) (bw : ∀ z, |w z| ≤ 1) :
    ∃ T : Lp ℂ 2 M →L[ℂ] Lp ℂ 2 M, ∀ (f : Lp ℂ 2 M) (g : Z → ℂ), ⇑f =ᵐ[M] g →
      ⇑(T f) =ᵐ[M] fun z => (w z : ℂ) * ∫ a, (w (e (p z, a)) : ℂ) * g (e (p z, a)) ∂κ (p z) := by
  have hpp : MeasurePreserving p M ρ := by
    refine ⟨hp, ?_⟩
    rw [← he.map_eq, Measure.map_map hp he.measurable]
    change (ρ.compProd κ).map (fun y => p (e (y.1, y.2))) = ρ
    simp only [hpe]
    exact Measure.fst_compProd ρ κ
  have hwc : Measurable fun z => (w z : ℂ) := Complex.measurable_ofReal.comp hw
  have bwc : ∀ z, ‖(w z : ℂ)‖ ≤ 1 := fun z => by rw [Complex.norm_real]; exact bw z
  let P := (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) p hpp).toContinuousLinearMap
  let Q := (multiplier M (fun z => (w z : ℂ)) hwc ⟨1, bwc⟩).comp P
  have hQ (g : Lp ℂ 2 ρ) : ⇑(Q g) =ᵐ[M] fun z => (w z : ℂ) * g (p z) := by
    filter_upwards [multiplier_ae M (fun z => (w z : ℂ)) hwc ⟨1, bwc⟩ (P g),
      Lp.coeFn_compMeasurePreserving g hpp] with z h₁ h₂
    change (multiplier M _ hwc ⟨1, bwc⟩ (P g)) z = _
    rw [h₁]
    exact congrArg _ h₂
  let k (g : Z → ℂ) (x : S) := ∫ a, (w (e (x, a)) : ℂ) * g (e (x, a)) ∂κ x
  have hw' (f : Lp ℂ 2 M) (g : Z → ℂ) (hg : ⇑f =ᵐ[M] g) : Integrable (fun z => (w z : ℂ) * g z) M :=
    (((Lp.memLp f).integrable one_le_two).congr hg).bdd_mul hwc.aestronglyMeasurable (c := 1) (.of_forall bwc)
  have hint (f : Lp ℂ 2 M) (g : Z → ℂ) (hg : ⇑f =ᵐ[M] g) :
      Integrable (fun y : S × A => (w (e y) : ℂ) * g (e y)) (ρ.compProd κ) :=
    (he.integrable_comp (hw' f g hg).aestronglyMeasurable).mpr (hw' f g hg)
  have hstar (f : Lp ℂ 2 M) (g : Z → ℂ) (hg : ⇑f =ᵐ[M] g) : ⇑(Q.adjoint f) =ᵐ[ρ] k g := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two)
      (hint f g hg).integral_compProd fun s hs _ => ?_
    let u : Lp ℂ 2 ρ := indicatorConstLp 2 hs (measure_ne_top ρ s) 1
    have h₁ : ∫ x in s, (Q.adjoint f) x ∂ρ = ⟪Q u, f⟫_ℂ := by
      rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top ρ s), ContinuousLinearMap.adjoint_inner_right]
    have hz : ⟪Q u, f⟫_ℂ = ∫ z, (p ⁻¹' s).indicator (fun z => (w z : ℂ) * g z) z ∂M := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg, hQ u, hpp.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn
        (p := 2) (hs := hs) (hμs := measure_ne_top ρ s) (c := (1 : ℂ)))] with z hfz h h'
      change u (p z) = s.indicator (fun _ => (1 : ℂ)) (p z) at h'
      rw [h, h', hfz, RCLike.inner_apply]
      by_cases hm : p z ∈ s
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show z ∈ p ⁻¹' s from hm), mul_one,
          Complex.conj_ofReal, mul_comm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show z ∉ p ⁻¹' s from hm), mul_zero,
          map_zero, mul_zero]
    have hmeas : MeasurableSet (p ⁻¹' s) := hp hs
    have hpre : e ⁻¹' (p ⁻¹' s) = s ×ˢ (Set.univ : Set A) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      exact iff_of_eq (congrArg (· ∈ s) (hpe y.1 y.2))
    rw [h₁, hz, integral_indicator hmeas, set_preserving he (hw' f g hg).aestronglyMeasurable hmeas,
      hpre, Measure.setIntegral_compProd hs MeasurableSet.univ (hint f g hg).integrableOn]
    simp only [Measure.restrict_univ, k]
  refine ⟨Q.comp Q.adjoint, fun f g hg => ?_⟩
  filter_upwards [hQ (Q.adjoint f), hpp.quasiMeasurePreserving.ae_eq_comp (hstar f g hg)] with z h₁ h₂
  change (Q (Q.adjoint f)) z = _
  rw [h₁]
  exact congrArg _ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
