module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Coarsen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Projection

/-! A joint density gives the conditional probabilities of every remote
finite reading, with a common estimate when the density changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Filter Finset
open Recovery.Block.Compact (Joint)

variable {Ω I : Type} {L L' B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K H : Ω × Ω → ℝ}
    [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I}

theorem joint_forecast (hL : L ≤ m) (hB : B ≤ m) (hK : Joint μ L B K)
    (hg : Measurable[B] g) (i : I) :
    (fun ω => ∫ y, K (ω,y) * mark g i y ∂μ) =ᵐ[μ] forecast (m := m) μ L g i := by
  have hg' := hg.mono hB le_rfl
  have hi : Measurable[B] (mark g i) := mark_measurable (m := B) hg i
  have hm (y) := mark_unit g i y
  let k (q : Ω × Ω) := K q * mark g i q.2
  have hkL : Measurable[L.prod m] k :=
    (hK.measurable.mono (MeasurableSpace.prod_mono le_rfl hB) le_rfl).mul
      ((hi.mono hB le_rfl).comp measurable_snd)
  have hk : Integrable k (μ.prod μ) := hK.integrable.mul_bdd
    ((mark_measurable hg' i).comp measurable_snd).aestronglyMeasurable
    (.of_forall fun q => (Real.norm_of_nonneg (hm q.2).1).trans_le (hm q.2).2)
  let G (x : Ω) := ∫ y, k (x,y) ∂μ
  have hG : Measurable[L] G :=
    (@StronglyMeasurable.integral_prod_right' Ω Ω ℝ L m (ν := μ) _ _ _ _
      hkL.stronglyMeasurable).measurable
  have hInt : Integrable G μ := hk.integral_prod_left
  have hi' : Integrable (mark g i) μ :=
    integrable_bound (mark_measurable hg' i) (.of_forall fun x =>
      (abs_of_nonneg (hm x).1).trans_le (hm x).2)
  refine ae_eq_condExp_of_forall_setIntegral_eq hL hi'
    (fun _ _ _ => hInt.integrableOn) ?_ hG.stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  let F (q : Ω × Ω) := S.indicator (fun _ => (1:ℝ)) q.1 * mark g i q.2
  have hF : Measurable[L.prod B] F :=
    (measurable_const.indicator hS |>.comp measurable_fst).mul (hi.comp measurable_snd)
  have hFb (q : Ω × Ω) : F q ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hs : q.1 ∈ S
    · simpa [F,hs] using hm q.2
    simp [F,hs]
  have ht := hK.test F hF hFb
  have hs := hL S hS
  have hEq (q : Ω × Ω) : K q * F q = (S.indicator (fun x => k (x,q.2))) q.1 := by
    by_cases hx : q.1 ∈ S <;> simp [F,k,hx]
  have hI : Integrable (fun q => K q * F q) (μ.prod μ) :=
    hK.integrable.mul_bdd
      (hF.mono (MeasurableSpace.prod_mono hL hB) le_rfl).aestronglyMeasurable
      (.of_forall fun q => (Real.norm_of_nonneg (hFb q).1).trans_le (hFb q).2)
  change (∫ x in S, G x ∂μ) = ∫ x in S, mark g i x ∂μ
  have h₁ : (∫ x, F (x,x) ∂μ) = ∫ x in S, mark g i x ∂μ := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (.of_forall fun x => by by_cases hx : x ∈ S <;> simp [F,hx])
  have h₂ : (∫ q, K q * F q ∂μ.prod μ) = ∫ x in S, G x ∂μ := by
    rw [integral_prod _ hI,← integral_indicator hs]
    apply integral_congr_ae
    exact .of_forall fun x => by
      simp only [hEq]
      by_cases hx : x ∈ S <;> simp [G,hx]
  rw [h₁,h₂] at ht
  exact ht.symm

variable [Fintype I]

theorem joint_forecast_distance (hL : L ≤ m) (hL' : L' ≤ m) (hB : B ≤ m)
    (hK : Joint μ L B K) (hH : Joint μ L' B H) (hg : Measurable[B] g) :
    (∑ i, ∫ ω, |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ∂μ) ≤
      ∫ q, |K q - H q| ∂μ.prod μ := by
  have hKM (i : I) := joint_forecast hL hB hK hg i
  have hHM (i : I) := joint_forecast hL' hB hH hg i
  let f (i : I) (q : Ω × Ω) := (K q - H q) * mark g i q.2
  have hi (i : I) : Measurable fun q : Ω × Ω => mark g i q.2 :=
    ((mark_measurable (m := B) hg i).mono hB le_rfl).comp measurable_snd
  have hb (i : I) : ∀ᵐ q : Ω × Ω ∂μ.prod μ, ‖mark g i q.2‖ ≤ 1 :=
    .of_forall fun q => (Real.norm_of_nonneg (mark_unit g i q.2).1).trans_le (mark_unit g i q.2).2
  have hf (i : I) : Integrable (f i) (μ.prod μ) :=
    (hK.integrable.sub hH.integrable).mul_bdd (hi i).aestronglyMeasurable (hb i)
  have he (i : I) : forecast (m := m) μ L g i - forecast (m := m) μ L' g i
      =ᵐ[μ] fun ω => ∫ y, f i (ω,y) ∂μ := by
    have hki := hK.integrable.mul_bdd (hi i).aestronglyMeasurable (hb i)
    have hhi := hH.integrable.mul_bdd (hi i).aestronglyMeasurable (hb i)
    filter_upwards [hKM i,hHM i,hki.prod_right_ae,hhi.prod_right_ae] with x hk hh hik hih
    change (forecast (m := m) μ L g i) x - (forecast (m := m) μ L' g i) x = _
    rw [← hk,← hh,← integral_sub hik hih]
    simp only [f,sub_mul]
  have hsum (y : Ω) : ∑ i, mark g i y = 1 := by
    classical
    rw [sum_eq_single (g y)]
    · simp [mark]
    · intro i _ hi
      simp [mark,Ne.symm hi]
    · simp
  calc
    _ ≤ ∑ i, ∫ q, |f i q| ∂μ.prod μ := by
      refine sum_le_sum fun i _ => ?_
      rw [show (∫ ω, |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ∂μ)
        = ∫ ω, |∫ y, f i (ω,y) ∂μ| ∂μ from integral_congr_ae ((he i).fun_comp abs)]
      rw [integral_prod _ (hf i).abs]
      exact integral_mono (hf i).integral_prod_left.abs (hf i).abs.integral_prod_left
        (fun _ => abs_integral_le_integral_abs)
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => (hf i).abs)]
      apply integral_congr_ae
      refine .of_forall fun q => ?_
      simp only [f,abs_mul,abs_of_nonneg (mark_unit g _ _).1,← mul_sum,hsum,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
