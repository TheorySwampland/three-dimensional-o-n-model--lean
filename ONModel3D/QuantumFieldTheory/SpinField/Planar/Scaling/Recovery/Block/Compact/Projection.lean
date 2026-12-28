module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Moment
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Passing from a separating-wall density to a smaller observed region -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

def Represents (μ : Measure Ω) (mA mB : MeasurableSpace Ω) (D : Ω × Ω → ℝ) : Prop :=
  letI := m
  ∀ F : Ω × Ω → ℝ, Measurable[mA.prod mB] F →
    (∀ q, F q ∈ Set.Icc (0:ℝ) 1) →
    (∫ σ, F (σ,σ) ∂μ) = ∫ q, D q * F q ∂μ.prod μ

variable [IsProbabilityMeasure μ]

theorem Joint.project (h : Joint μ mA mB K) (ha : mA ≤ m) (hb : mB ≤ m)
    (hi : Integrable D (μ.prod μ)) (hd : Represents μ mA mB D) :
    K =ᵐ[μ.prod μ] (μ.prod μ)[D | mA.prod mB] := by
  have hm := MeasurableSpace.prod_mono ha hb
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => h.integrable.integrableOn) ?_ h.measurable.aestronglyMeasurable
  intro S hs _
  let F := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable[mA.prod mB] F := measurable_const.indicator hs
  have hp (q) : F q ∈ Set.Icc (0:ℝ) 1 := by by_cases hq : q ∈ S <;> simp [F,hq]
  have ht := (h.test F hf hp).symm.trans (hd F hf hp)
  simpa only [F,← Set.indicator_mul_right,mul_one,integral_indicator (hm S hs)] using ht

theorem Represents.exists_joint (h : Represents μ mA mB D)
    (ha : mA ≤ m) (hb : mB ≤ m) (hi : Integrable D (μ.prod μ)) (hp : ∀ q, 0 ≤ D q) :
    ∃ K, Joint μ mA mB K := by
  let P := (μ.prod μ)[D | mA.prod mB]
  let K q := max 0 (P q)
  have he : K =ᵐ[μ.prod μ] P :=
    (condExp_nonneg (.of_forall hp) (m := mA.prod mB)).mono fun _ h => max_eq_right h
  have hm := MeasurableSpace.prod_mono ha hb
  have hP : Measurable[mA.prod mB] P := stronglyMeasurable_condExp.measurable
  refine ⟨K,measurable_const.max hP,integrable_condExp.congr he.symm,fun _ => le_max_left _ _,?_⟩
  intro F hf hv
  have hx : ∀ᵐ q ∂μ.prod μ, ‖F q‖ ≤ 1 :=
    .of_forall fun q => (Real.norm_of_nonneg (hv q).1).trans_le (hv q).2
  have hu := condExp_mul_of_stronglyMeasurable_right hf.stronglyMeasurable
    (hi.mul_bdd (hf.mono hm le_rfl).aestronglyMeasurable hx) hi
  exact (h F hf hv).trans ((integral_condExp (μ := μ.prod μ) (f := D * F) hm).symm.trans
    (integral_congr_ae (hu.trans (he.symm.mul (EventuallyEq.refl _ F)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
