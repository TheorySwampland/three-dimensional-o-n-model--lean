module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Rectangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Positive.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Operators on the two sides of a conditional product. An operator that commutes
with the functions of one side and with its positive reset commutes with every
operator that has the same property for the other side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae rectangle_zero_of_map vector_zero_of_local_zero)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset (Table)
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B] {D : Table C A B}
variable {R V M N : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law} (hR : Resets D R D.left) (hV : Resets D V D.right)

/-- The common strictly positive vector. -/
private def base (R V : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law) : Lp ℂ 2 D.law := V (R (Lp.const 2 D.law 1))

include hR hV in
private theorem base_ae : ⇑(base R V) =ᵐ[D.law] fun z => weightA D (sideA z) * weightB D (sideB z) := by
  have h₁ : ⇑(R (Lp.const 2 D.law 1)) =ᵐ[D.law] fun z => weightA D (sideA z) := by
    refine (hR _ _ (const_ae D)).trans (.of_forall fun z => ?_)
    simp only [Table.left, mul_one, weightA, sideA]
  refine (hV _ _ h₁).trans (.of_forall fun z => ?_)
  exact congrFun (right_factor D (weightA D)) z

include hR hV in
private theorem first (hMV : Commute M V) (E : Set (C × A)) (hE : MeasurableSet E) :
    ∃ G : C × A → ℂ, Measurable G ∧ ⇑(M (cut D.law (sideA ⁻¹' E) (sideA_measurable hE) (base R V)))
      =ᵐ[D.law] fun z => G (sideA z) * base R V z := by
  have h₁ : ⇑(R (Lp.const 2 D.law 1)) =ᵐ[D.law] fun z => weightA D (sideA z) := by
    refine (hR _ _ (const_ae D)).trans (.of_forall fun z => ?_)
    simp only [Table.left, mul_one, weightA, sideA]
  let w := cut D.law (sideA ⁻¹' E) (sideA_measurable hE) (R (Lp.const 2 D.law 1))
  have hw : ⇑w =ᵐ[D.law] fun z => E.indicator (weightA D) (sideA z) := by
    filter_upwards [h₁, cut_ae D.law _ (sideA_measurable hE) (R (Lp.const 2 D.law 1))] with z h₁ h₂
    rw [h₂]
    by_cases hz : sideA z ∈ E
    · rw [indicator_of_mem hz, ← h₁, indicator_of_mem (show z ∈ sideA ⁻¹' E from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ sideA ⁻¹' E from hz)]
  have he : V w = cut D.law (sideA ⁻¹' E) (sideA_measurable hE) (base R V) := by
    apply Lp.ext
    filter_upwards [hV _ _ hw, cut_ae D.law _ (sideA_measurable hE) (base R V), base_ae hR hV] with z h₂ h₃ h₄
    rw [h₂, h₃, right_factor]
    change E.indicator (weightA D) (sideA z) * weightB D (sideB z) = _
    by_cases hz : sideA z ∈ E
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ sideA ⁻¹' E from hz), h₄]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ sideA ⁻¹' E from hz), zero_mul]
  let W (y : C × A) : ℂ := ∫ b, (D.s y.1 b : ℂ) * M w (y.1, y.2, b) ∂D.ν y.1
  have hW : Measurable W := by
    have hs : StronglyMeasurable fun p : (C × A) × B => (D.s p.1.1 p.2 : ℂ) * M w (p.1.1, p.1.2, p.2) :=
      ((Complex.measurable_ofReal.comp (D.measurable_s.comp
        (measurable_fst.fst.prodMk measurable_snd))).mul ((Lp.stronglyMeasurable (M w)).measurable.comp
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).stronglyMeasurable
    exact (hs.integral_kernel_prod_right' (κ := D.ν.prodMkRight A)).measurable
  have hm : Measurable fun c => ∫ b, (D.s c b : ℂ) ∂D.ν c :=
    ((Complex.measurable_ofReal.comp D.measurable_s).stronglyMeasurable.integral_kernel_prod_right'
      (κ := D.ν)).measurable
  have hn : Measurable fun c => ∫ a, (D.r c a : ℂ) ∂D.μ c :=
    ((Complex.measurable_ofReal.comp D.measurable_r).stronglyMeasurable.integral_kernel_prod_right'
      (κ := D.μ)).measurable
  have hA : Measurable (weightA D) := (Complex.measurable_ofReal.comp D.measurable_r).mul (hn.comp measurable_fst)
  refine ⟨fun y => W y / (weightA D y * ∫ b, (D.s y.1 b : ℂ) ∂D.ν y.1),
    hW.div (hA.mul (hm.comp measurable_fst)), ?_⟩
  rw [← he, show M (V w) = V (M w) from DFunLike.congr_fun hMV.eq w]
  filter_upwards [hV (M w) _ .rfl, base_ae hR hV] with z h₂ h₃
  rw [h₂, h₃]
  have n₁ := meanB D z.1
  have n₂ : weightA D (sideA z) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (D.r_pos _ _).ne') (meanA D z.1)
  change (D.s z.1 z.2.2 : ℂ) * W (sideA z) = W (sideA z) / (weightA D (sideA z) * ∫ b, (D.s z.1 b : ℂ) ∂D.ν z.1) *
    (weightA D (sideA z) * ((D.s z.1 z.2.2 : ℂ) * ∫ b, (D.s z.1 b : ℂ) ∂D.ν z.1))
  field_simp

include hR hV in
private theorem second (hNR : Commute N R) (E : Set (C × B)) (hE : MeasurableSet E) :
    ∃ G : C × B → ℂ, Measurable G ∧ ⇑(N (cut D.law (sideB ⁻¹' E) (sideB_measurable hE) (base R V)))
      =ᵐ[D.law] fun z => G (sideB z) * base R V z := by
  have h₁ : ⇑(V (Lp.const 2 D.law 1)) =ᵐ[D.law] fun z => weightB D (sideB z) := by
    refine (hV _ _ (const_ae D)).trans (.of_forall fun z => ?_)
    simp only [Table.right, mul_one, weightB, sideB]
  let w := cut D.law (sideB ⁻¹' E) (sideB_measurable hE) (V (Lp.const 2 D.law 1))
  have hw : ⇑w =ᵐ[D.law] fun z => E.indicator (weightB D) (sideB z) := by
    filter_upwards [h₁, cut_ae D.law _ (sideB_measurable hE) (V (Lp.const 2 D.law 1))] with z h₁ h₂
    rw [h₂]
    by_cases hz : sideB z ∈ E
    · rw [indicator_of_mem hz, ← h₁, indicator_of_mem (show z ∈ sideB ⁻¹' E from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ sideB ⁻¹' E from hz)]
  have he : R w = cut D.law (sideB ⁻¹' E) (sideB_measurable hE) (base R V) := by
    apply Lp.ext
    filter_upwards [hR _ _ hw, cut_ae D.law _ (sideB_measurable hE) (base R V), base_ae hR hV] with z h₂ h₃ h₄
    rw [mul_comm] at h₄
    rw [h₂, h₃, left_factor]
    change E.indicator (weightB D) (sideB z) * weightA D (sideA z) = _
    by_cases hz : sideB z ∈ E
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ sideB ⁻¹' E from hz), h₄]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ sideB ⁻¹' E from hz), zero_mul]
  let W (y : C × B) : ℂ := ∫ a, (D.r y.1 a : ℂ) * N w (y.1, a, y.2) ∂D.μ y.1
  have hW : Measurable W := by
    have hs : StronglyMeasurable fun p : (C × B) × A => (D.r p.1.1 p.2 : ℂ) * N w (p.1.1, p.2, p.1.2) :=
      ((Complex.measurable_ofReal.comp (D.measurable_r.comp
        (measurable_fst.fst.prodMk measurable_snd))).mul ((Lp.stronglyMeasurable (N w)).measurable.comp
          (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))).stronglyMeasurable
    exact (hs.integral_kernel_prod_right' (κ := D.μ.prodMkRight B)).measurable
  have hm : Measurable fun c => ∫ b, (D.s c b : ℂ) ∂D.ν c :=
    ((Complex.measurable_ofReal.comp D.measurable_s).stronglyMeasurable.integral_kernel_prod_right'
      (κ := D.ν)).measurable
  have hn : Measurable fun c => ∫ a, (D.r c a : ℂ) ∂D.μ c :=
    ((Complex.measurable_ofReal.comp D.measurable_r).stronglyMeasurable.integral_kernel_prod_right'
      (κ := D.μ)).measurable
  have hA : Measurable (weightB D) := (Complex.measurable_ofReal.comp D.measurable_s).mul (hm.comp measurable_fst)
  refine ⟨fun y => W y / (weightB D y * ∫ a, (D.r y.1 a : ℂ) ∂D.μ y.1),
    hW.div (hA.mul (hn.comp measurable_fst)), ?_⟩
  rw [← he, show N (R w) = R (N w) from DFunLike.congr_fun hNR.eq w]
  filter_upwards [hR (N w) _ .rfl, base_ae hR hV] with z h₂ h₃
  rw [h₂, h₃]
  have n₁ := meanA D z.1
  have n₂ : weightB D (sideB z) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (D.s_pos _ _).ne') (meanB D z.1)
  rw [mul_comm (weightA D _)]
  change (D.r z.1 z.2.1 : ℂ) * W (sideB z) = W (sideB z) / (weightB D (sideB z) * ∫ a, (D.r z.1 a : ℂ) ∂D.μ z.1) *
    (weightB D (sideB z) * ((D.r z.1 z.2.1 : ℂ) * ∫ a, (D.r z.1 a : ℂ) ∂D.μ z.1))
  field_simp

include hR hV in
/-- Operators of the two sides of a conditional product commute. -/
theorem couple (hM : ∀ F hF, Commute M (cut D.law (sideB ⁻¹' F) (sideB_measurable hF))) (hMV : Commute M V)
    (hN : ∀ E hE, Commute N (cut D.law (sideA ⁻¹' E) (sideA_measurable hE))) (hNR : Commute N R) :
    Commute M N := by
  let ξ := base R V
  have hξ : ∀ᵐ z ∂D.law, ξ z ≠ 0 := by
    filter_upwards [base_ae hR hV] with z hz
    rw [hz]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (D.r_pos _ _).ne') (meanA D _))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (D.s_pos _ _).ne') (meanB D _))
  have hc (E : Set (C × A)) (hE : MeasurableSet E) (F : Set (C × B)) (hF : MeasurableSet F) :
      M (N (cut D.law _ (sideA_measurable hE) (cut D.law _ (sideB_measurable hF) ξ))) =
        N (M (cut D.law _ (sideA_measurable hE) (cut D.law _ (sideB_measurable hF) ξ))) := by
    obtain ⟨G, hG, h₁⟩ := first hR hV hMV E hE
    obtain ⟨K, hK, h₂⟩ := second hR hV hNR F hF
    set p := cut D.law _ (sideA_measurable hE)
    set q := cut D.law _ (sideB_measurable hF)
    have hpq : p (q ξ) = q (p ξ) := by
      apply Lp.ext
      filter_upwards [cut_ae D.law _ (sideA_measurable hE) (q ξ), cut_ae D.law _ (sideB_measurable hF) ξ,
        cut_ae D.law _ (sideB_measurable hF) (p ξ), cut_ae D.law _ (sideA_measurable hE) ξ] with z e₁ e₂ e₃ e₄
      replace e₂ : (q ξ : Lp ℂ 2 D.law) z = _ := e₂
      replace e₄ : (p ξ : Lp ℂ 2 D.law) z = _ := e₄
      rw [e₁, e₃]
      by_cases hz : z ∈ sideA ⁻¹' E <;> by_cases hw : z ∈ sideB ⁻¹' F <;> simp [hz, hw, e₂, e₄]
    have hl : ⇑(M (N (p (q ξ)))) =ᵐ[D.law] fun z => K (sideB z) * M (p ξ) z := by
      refine pull sideB_measurable hM hK ?_
      rw [show N (p (q ξ)) = p (N (q ξ)) from DFunLike.congr_fun (hN E hE).eq (q ξ)]
      filter_upwards [cut_ae D.law _ (sideA_measurable hE) (N (q ξ)), h₂,
        cut_ae D.law _ (sideA_measurable hE) ξ] with z e₁ e₂ e₃
      rw [e₁, e₃]
      by_cases hz : z ∈ sideA ⁻¹' E
      · rw [indicator_of_mem hz, indicator_of_mem hz, e₂]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    have hr : ⇑(N (M (p (q ξ)))) =ᵐ[D.law] fun z => G (sideA z) * N (q ξ) z := by
      refine pull sideA_measurable hN hG ?_
      rw [hpq, show M (q (p ξ)) = q (M (p ξ)) from DFunLike.congr_fun (hM F hF).eq (p ξ)]
      filter_upwards [cut_ae D.law _ (sideB_measurable hF) (M (p ξ)), h₁,
        cut_ae D.law _ (sideB_measurable hF) ξ] with z e₁ e₂ e₃
      rw [e₁, e₃]
      by_cases hz : z ∈ sideB ⁻¹' F
      · rw [indicator_of_mem hz, indicator_of_mem hz, e₂]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    apply Lp.ext
    filter_upwards [hl, hr, h₁, h₂] with z e₁ e₂ e₃ e₄
    rw [e₁, e₂, e₃, e₄]
    ring
  have hadj (y : Lp ℂ 2 D.law) : (M * N - N * M).adjoint y = 0 := by
    set v := (M * N - N * M).adjoint y
    have hi := L2.integrable_inner (𝕜 := ℂ) ξ v
    have hz := rectangle_zero_of_map hi (fun z => (sideA z, sideB z)) (fun w => (w.1.1, w.1.2, w.2.2))
      (sideA_measurable.prodMk sideB_measurable)
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)) (fun _ => rfl)
      fun E hE F hF => by
        have h₀ : ⟪cut D.law _ (sideA_measurable hE) (cut D.law _ (sideB_measurable hF) ξ), v⟫_ℂ = 0 := by
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪M (N _) - N (M _), y⟫_ℂ = 0
          rw [hc E hE F hF, sub_self, inner_zero_left]
        rw [L2.inner_def] at h₀
        rw [← h₀, ← integral_indicator ((sideA_measurable.prodMk sideB_measurable) (hE.prod hF))]
        apply integral_congr_ae
        filter_upwards [cut_ae D.law _ (sideA_measurable hE) (cut D.law _ (sideB_measurable hF) ξ),
          cut_ae D.law _ (sideB_measurable hF) ξ] with z e₁ e₂
        rw [e₁]
        by_cases h : sideA z ∈ E <;> by_cases h' : sideB z ∈ F <;> simp [indicator, h, h', e₂]
    refine vector_zero_of_local_zero ξ v hξ fun s hs => ?_
    exact setIntegral_eq_zero_of_ae_eq_zero (hz.mono fun z h _ => h)
  change M * N = N * M
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_)
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right, zero_apply, inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
