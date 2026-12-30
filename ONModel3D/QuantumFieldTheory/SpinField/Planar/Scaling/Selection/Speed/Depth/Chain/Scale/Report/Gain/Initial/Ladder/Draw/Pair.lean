module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Decoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two letters read independently in the same tile. The reconstruction
of the pair uses both public variables and both families of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open UniqueCFT.Report (Law)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Quantize (weight integrable_weight)

variable {A₁ A₂ E₁ E₂ I₁ I₂ : Type} [Fintype A₁] [MeasurableSpace A₁]
    [MeasurableSingletonClass A₁] [Fintype A₂] [MeasurableSpace A₂] [MeasurableSingletonClass A₂]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [Fintype I₁] [Fintype I₂]
    {π₁ : Measure E₁} [IsProbabilityMeasure π₁] {π₂ : Measure E₂} [IsProbabilityMeasure π₂]

def unzip (p : (E₁ × E₂) × ((I₁ ⊕ I₂) × Fin 2 → ℝ)) :
    (E₁ × (I₁ × Fin 2 → ℝ)) × (E₂ × (I₂ × Fin 2 → ℝ)) :=
  ((p.1.1,fun k => p.2 (.inl k.1,k.2)),(p.1.2,fun k => p.2 (.inr k.1,k.2)))

private def halves (I₁ I₂ : Type) :
    ((I₁ ⊕ I₂) × Fin 2 → ℝ) ≃ᵐ (I₁ × Fin 2 → ℝ) × (I₂ × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.sumProdDistrib I₁ I₂ (Fin 2))).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)

omit [Fintype I₁] [Fintype I₂] in
private theorem halves_apply (y : (I₁ ⊕ I₂) × Fin 2 → ℝ) :
    halves I₁ I₂ y = (fun k => y (.inl k.1,k.2),fun k => y (.inr k.1,k.2)) := by
  let e := Equiv.sumProdDistrib I₁ I₂ (Fin 2)
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e y (.inl k.1,k.2)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e y (.inr k.1,k.2)

private theorem halves_preserving : MeasurePreserving (halves I₁ I₂) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _)

private theorem shuffle {X₁ X₂ Y₁ Y₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (μ₁ : Measure X₁) [SigmaFinite μ₁]
    (μ₂ : Measure X₂) [SigmaFinite μ₂] (ν₁ : Measure Y₁) [SigmaFinite ν₁] (ν₂ : Measure Y₂)
    [SigmaFinite ν₂] :
    MeasurePreserving (fun p : (X₁ × X₂) × (Y₁ × Y₂) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  have h₁ := measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)
  have h₂ := (MeasurePreserving.id μ₁).prod (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ₂ ν₁ ν₂))
  have h₃ := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₁)).prod (MeasurePreserving.id ν₂))
  have h₄ := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)
  have h₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

theorem unzip_preserving : MeasurePreserving (unzip (E₁ := E₁) (E₂ := E₂) (I₁ := I₁) (I₂ := I₂))
    ((π₁.prod π₂).prod volume) ((π₁.prod volume).prod (π₂.prod volume)) := by
  have h := (shuffle π₁ π₂ (volume : Measure (I₁ × Fin 2 → ℝ))
    (volume : Measure (I₂ × Fin 2 → ℝ))).comp
      ((MeasurePreserving.id (π₁.prod π₂)).prod (halves_preserving (I₁ := I₁) (I₂ := I₂)))
  convert h using 1
  funext p
  simp only [Function.comp_apply,Prod.map,halves_apply]
  rfl

def tensor (D₁ : Decoder A₁ (E₁ × (I₁ × Fin 2 → ℝ)) (π₁.prod volume))
    (D₂ : Decoder A₂ (E₂ × (I₂ × Fin 2 → ℝ)) (π₂.prod volume)) :
    Decoder (A₁ × A₂) ((E₁ × E₂) × ((I₁ ⊕ I₂) × Fin 2 → ℝ)) ((π₁.prod π₂).prod volume) where
  word p := (D₁.word (unzip p).1,D₂.word (unzip p).2)
  measurable := by
    have h := (unzip_preserving (π₁ := π₁) (π₂ := π₂) (I₁ := I₁) (I₂ := I₂)).measurable
    exact (D₁.measurable.comp (measurable_fst.comp h)).prodMk
      (D₂.measurable.comp (measurable_snd.comp h))
  weight p := D₁.weight (unzip p).1 * D₂.weight (unzip p).2
  integrable := unzip_preserving.integrable_comp_of_integrable (D₁.integrable.mul_prod D₂.integrable)
  positive := by
    have h₁ := (Measure.quasiMeasurePreserving_fst (ν := π₂.prod (volume : Measure (I₂ × Fin 2 → ℝ)))).ae D₁.positive
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := π₁.prod (volume : Measure (I₁ × Fin 2 → ℝ)))).ae D₂.positive
    exact (unzip_preserving.quasiMeasurePreserving.ae (h₁.and h₂)).mono fun p hp => mul_pos hp.1 hp.2
  unit := by
    rintro ⟨a,b⟩
    let S₁ := D₁.word ⁻¹' {a}
    let S₂ := D₂.word ⁻¹' {b}
    have h₁ : MeasurableSet S₁ := D₁.measurable (measurableSet_singleton _)
    have h₂ : MeasurableSet S₂ := D₂.measurable (measurableSet_singleton _)
    have hs : (fun p : (E₁ × E₂) × ((I₁ ⊕ I₂) × Fin 2 → ℝ) =>
        (D₁.word (unzip p).1,D₂.word (unzip p).2)) ⁻¹' {(a,b)} = unzip ⁻¹' (S₁ ×ˢ S₂) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_prod,S₁,S₂]
    have hi : Integrable (fun q => D₁.weight q.1 * D₂.weight q.2)
        (((π₁.prod volume).prod (π₂.prod volume)).restrict (S₁ ×ˢ S₂)) :=
      (D₁.integrable.mul_prod D₂.integrable).integrableOn
    rw [hs]
    have hm := unzip_preserving (π₁ := π₁) (π₂ := π₂) (I₁ := I₁) (I₂ := I₂)
    calc
      _ = ∫ q in S₁ ×ˢ S₂, D₁.weight q.1 * D₂.weight q.2
          ∂(π₁.prod volume).prod (π₂.prod volume) := by
        have hr := hm.restrict_preimage (h₁.prod h₂)
        rw [← hr.map_eq] at hi ⊢
        exact (integral_map hr.measurable.aemeasurable hi.aestronglyMeasurable).symm
      _ = 1 := by
        rw [setIntegral_prod_mul,D₁.unit,D₂.unit,one_mul]

theorem tensor_loss (D₁ : Decoder A₁ (E₁ × (I₁ × Fin 2 → ℝ)) (π₁.prod volume))
    (D₂ : Decoder A₂ (E₂ × (I₂ × Fin 2 → ℝ)) (π₂.prod volume)) (p : Law A₁) (q : Law A₂)
    {F₁ : E₁ → I₁ × Fin 2 → ℝ} (h₁ : Measurable F₁) {F₂ : E₂ → I₂ × Fin 2 → ℝ}
    (h₂ : Measurable F₂) (F : E₁ × E₂ → (I₁ ⊕ I₂) × Fin 2 → ℝ)
    (hl : ∀ e k, F e (.inl k.1,k.2) = F₁ e.1 k) (hr : ∀ e k, F e (.inr k.1,k.2) = F₂ e.2 k) :
    loss (tensor D₁ D₂) (p.pair q) F ≤ loss D₁ p F₁ + loss D₂ q F₂ := by
  let f₁ (x : E₁ × (I₁ × Fin 2 → ℝ)) := D₁.weight x * p.mass (D₁.word x)
  let f₂ (x : E₂ × (I₂ × Fin 2 → ℝ)) := D₂.weight x * q.mass (D₂.word x)
  let g₁ (x : E₁ × (I₁ × Fin 2 → ℝ)) := weight F₁ x
  let g₂ (x : E₂ × (I₂ × Fin 2 → ℝ)) := weight F₂ x
  have i₁ : Integrable f₁ (π₁.prod volume) := filled_integrable D₁ p.mass
  have i₂ : Integrable f₂ (π₂.prod volume) := filled_integrable D₂ q.mass
  have j₁ : Integrable g₁ (π₁.prod volume) := integrable_weight π₁ h₁
  have j₂ : Integrable g₂ (π₂.prod volume) := integrable_weight π₂ h₂
  have he (x : (E₁ × E₂) × ((I₁ ⊕ I₂) × Fin 2 → ℝ)) :
      |(tensor D₁ D₂).weight x * (p.pair q).mass ((tensor D₁ D₂).word x) - weight F x| =
        (fun y : (E₁ × (I₁ × Fin 2 → ℝ)) × (E₂ × (I₂ × Fin 2 → ℝ)) =>
          |f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2|) (unzip x) := by
    refine congrArg abs (congrArg₂ (· - ·) ?_ ?_)
    · change D₁.weight (unzip x).1 * D₂.weight (unzip x).2 *
        (p.mass (D₁.word (unzip x).1) * q.mass (D₂.word (unzip x).2)) = _
      simp only [f₁,f₂]
      ring
    · have hs := Fintype.prod_equiv (Equiv.sumProdDistrib I₁ I₂ (Fin 2))
        (fun k => ProbabilityTheory.gaussianPDFReal (F x.1 k) (1 ^ 2 : ℝ).toNNReal (x.2 k))
        (Sum.elim (fun k => ProbabilityTheory.gaussianPDFReal (F₁ x.1.1 k) (1 ^ 2 : ℝ).toNNReal
            (x.2 (.inl k.1,k.2)))
          fun k => ProbabilityTheory.gaussianPDFReal (F₂ x.1.2 k) (1 ^ 2 : ℝ).toNNReal
            (x.2 (.inr k.1,k.2)))
        (by
          rintro ⟨i | i,k⟩
          · exact congrArg (fun t => ProbabilityTheory.gaussianPDFReal t _ _) (hl x.1 (i,k))
          · exact congrArg (fun t => ProbabilityTheory.gaussianPDFReal t _ _) (hr x.1 (i,k)))
      rw [Fintype.prod_sum_type] at hs
      exact hs
  have hi : Integrable (fun y : (E₁ × (I₁ × Fin 2 → ℝ)) × (E₂ × (I₂ × Fin 2 → ℝ)) =>
      |f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2|) ((π₁.prod volume).prod (π₂.prod volume)) :=
    ((i₁.mul_prod i₂).sub (j₁.mul_prod j₂)).abs
  have hs := unzip_preserving (π₁ := π₁) (π₂ := π₂) (I₁ := I₁) (I₂ := I₂)
  have k₁ : Integrable (fun y => |f₁ y.1 - g₁ y.1| * |f₂ y.2|)
      ((π₁.prod volume).prod (π₂.prod volume)) := (i₁.sub j₁).abs.mul_prod i₂.abs
  have k₂ : Integrable (fun y => |g₁ y.1| * |f₂ y.2 - g₂ y.2|)
      ((π₁.prod volume).prod (π₂.prod volume)) := j₁.abs.mul_prod (i₂.sub j₂).abs
  calc
    _ = ∫ x, (fun y : (E₁ × (I₁ × Fin 2 → ℝ)) × (E₂ × (I₂ × Fin 2 → ℝ)) =>
          |f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2|) (unzip x) ∂(π₁.prod π₂).prod volume :=
      integral_congr_ae (.of_forall he)
    _ = ∫ y, |f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2|
        ∂(π₁.prod volume).prod (π₂.prod volume) := by
      rw [← hs.map_eq] at hi ⊢
      exact (integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable).symm
    _ ≤ ∫ y, (|f₁ y.1 - g₁ y.1| * |f₂ y.2| + |g₁ y.1| * |f₂ y.2 - g₂ y.2|)
        ∂(π₁.prod volume).prod (π₂.prod volume) := by
      refine integral_mono hi (k₁.add k₂) fun y => ?_
      change |f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2| ≤ _
      rw [show f₁ y.1 * f₂ y.2 - g₁ y.1 * g₂ y.2 =
        (f₁ y.1 - g₁ y.1) * f₂ y.2 + g₁ y.1 * (f₂ y.2 - g₂ y.2) by ring,← abs_mul,← abs_mul]
      exact abs_add_le _ _
    _ = _ := by
      rw [integral_add k₁ k₂,integral_prod_mul (fun x => |f₁ x - g₁ x|) (fun y => |f₂ y|),
        integral_prod_mul (fun x => |g₁ x|) (fun y => |f₂ y - g₂ y|)]
      have ha : (∫ x, |f₂ x| ∂π₂.prod volume) = 1 := filled_total D₂ q
      have hb : (∫ x, |g₁ x| ∂π₁.prod volume) = 1 := weight_total h₁
      rw [ha,hb,mul_one,one_mul]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
