module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Fence
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Gradient
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Turn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded function of finitely many sites with continuous quadrant derivatives at
inner angles becomes smooth after the cutoff near the ends of the quadrants. The
product with a function with integrable gradient has an integrable gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Span (inner)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site}
  {δ : ℝ} {x k : Site} {η : SpinConfiguration N} {κ G : SpinConfiguration N → ℝ}
  {D D' : Site → SpinConfiguration N → ℝ}

/-- A bounded function of the environment on S with continuous quadrant
derivatives at inner angles, which may be large near the ends of the quadrants. -/
structure Sloped (E : Axes N) (S : Finset Site) (κ : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ) : Prop where
  measurable : Measurable κ
  bound : ∀ η, |κ η| ≤ 1
  dependsOn : DependsOn κ (S : Set Site)
  continuous : ContinuousOn κ (inner E (S : Set Site))
  continuous_deriv : ∀ x, ContinuousOn (D x) (inner E (S : Set Site))
  outside : ∀ x ∉ S, ∀ η, D x η = 0
  deriv : ∀ x, ∀ η ∈ inner E (S : Set Site), HasDerivAt (fun θ => κ (swirlAt E x θ η)) (D x η) 0

theorem isOpen_inner (E : Axes N) (S : Finset Site) : IsOpen (inner E (S : Set Site)) := by
  have h : inner E (S : Set Site) = ⋂ z ∈ S, {η | 0 < ⟪E.p, (η z).val⟫_ℝ} ∩ {η | 0 < ⟪E.q, (η z).val⟫_ℝ} := by
    ext η
    simp [Span.inner]
  rw [h]
  exact isOpen_biInter_finset fun z _ =>
    (isOpen_lt continuous_const (Span.continuous_coordinate E.p z)).inter
      (isOpen_lt continuous_const (Span.continuous_coordinate E.q z))

theorem inner_or (h : η ∈ covered E) (S : Finset Site) :
    η ∈ inner E (S : Set Site) ∨ ∃ k ∈ S, cross E k η ≤ 0 := by
  by_contra hn
  push Not at hn
  refine hn.1 fun z hz => ?_
  have h1 := hn.2 z hz
  have h2 := h z
  constructor
  · refine h2.1.lt_of_ne fun h3 => h1.ne' ?_
    rw [cross, ← h3, zero_mul]
  · refine h2.2.lt_of_ne fun h3 => h1.ne' ?_
    rw [cross, ← h3, mul_zero]

/-- A function which is continuous at inner angles, times the cutoff or its derivative. -/
theorem continuousOn_fence_mul (hδ : 0 < δ) {F f : SpinConfiguration N → ℝ} (hF : Continuous F)
    (h0 : ∀ η, ∀ k ∈ S, cross E k η < δ → F η = 0) (hf : ContinuousOn f (inner E (S : Set Site))) :
    ContinuousOn (fun η => F η * f η) (covered E) := by
  intro η hη
  refine ContinuousAt.continuousWithinAt ?_
  rcases inner_or hη S with h | ⟨k, hk, h⟩
  · exact hF.continuousAt.mul (hf.continuousAt ((isOpen_inner E S).mem_nhds h))
  · have h1 : ∀ᶠ ζ in 𝓝 η, F ζ * f ζ = 0 := by
      have h2 : {ζ | cross E k ζ < δ} ∈ 𝓝 η :=
        (isOpen_lt (continuous_cross E k) continuous_const).mem_nhds (h.trans_lt hδ)
      filter_upwards [h2] with ζ hζ
      rw [h0 ζ k hk hζ, zero_mul]
    have h3 : (fun ζ => F ζ * f ζ) =ᶠ[𝓝 η] fun _ => 0 := h1
    exact (continuousAt_const (y := (0:ℝ))).congr (EventuallyEq.symm h3)

/-- The cutoff makes the function smooth. -/
theorem Sloped.smooth (h : Sloped E S κ D) (hδ : 0 < δ) :
    IsSmooth E S (fun η => fence E S δ η * κ η)
      fun x η => fence E S δ η * D x η + fenceSlope E S δ x η * κ η where
  dependsOn η ζ he := by
    have h1 : fence E S δ η = fence E S δ ζ := Finset.prod_congr rfl fun k hk => by
      rw [cross, cross, he k hk]
    simp only [h1, h.dependsOn he]
  continuous := continuousOn_fence_mul hδ (continuous_fence E S δ)
    (fun η k hk hc => (fence_zero hk hc hδ k).1) h.continuous
  continuous_deriv x := (continuousOn_fence_mul hδ (continuous_fence E S δ)
    (fun η k hk hc => (fence_zero hk hc hδ k).1) (h.continuous_deriv x)).add
      (continuousOn_fence_mul hδ (continuous_fenceSlope E S δ x)
        (fun η k hk hc => (fence_zero hk hc hδ x).2) h.continuous)
  outside x hx η := by rw [h.outside x hx, fenceSlope, ite_eq_right hx, mul_zero, zero_mul, add_zero]
  deriv x η hη hp hq := by
    have h0 : swirlAt E x 0 η = η := Local.swirlAt_zero E x η
    rcases inner_or hη S with h1 | ⟨k, hk, h1⟩
    · have h2 := (hasDerivAt_fence E S δ x η).mul (h.deriv x η h1)
      rw [h0] at h2
      exact h2.congr_deriv (add_comm _ _)
    · have hkx : k ≠ x := by
        rintro rfl
        exact absurd h1 (not_le.mpr (mul_pos hp hq))
      have h2 (θ : ℝ) : fence E S δ (swirlAt E x θ η) = 0 :=
        (fence_zero hk (by rw [cross_swirl_ne hkx]; exact h1.trans_lt hδ) hδ x).1
      have h3 := fence_zero hk (h1.trans_lt hδ) hδ x
      simp only [h2, h3.1, h3.2, zero_mul, add_zero]
      exact hasDerivAt_const _ _

theorem isCompact_covered (E : Axes N) : IsCompact (covered E) := (isClosed_covered E).isCompact

/-- A smooth function times a function with integrable gradient. -/
theorem HasGradient.smooth_mul {F : SpinConfiguration N → ℝ} (hF : IsSmooth E S F D')
    (hG : HasGradient E ν G D) :
    HasGradient E ν (fun η => F η * G η) fun x η => F η * D x η + D' x η * G η := by
  have hae := Walk.ae_shade_covered E ν
  have hFm := (integrable_covered ν hF.continuous).aestronglyMeasurable
  have hDm (x) := (integrable_covered ν (hF.continuous_deriv x)).aestronglyMeasurable
  obtain ⟨A, hA⟩ := (isCompact_covered E).exists_bound_of_continuousOn hF.continuous
  have hB (x : Site) := (isCompact_covered E).exists_bound_of_continuousOn (hF.continuous_deriv x)
  choose B hB using hB
  let A' := |A| + 1
  let T := ∑ x ∈ S, |B x|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA' : 0 < A' := by positivity
  refine ⟨hFm.mul hG.measurable, fun x => (hFm.mul (hG.measurable_deriv x)).add
    ((hDm x).mul hG.measurable), fun ε hε => ?_⟩
  let K : ℝ≥0∞ := ENNReal.ofReal (A' + T)
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hK1 : K ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨S₁, G₁, D₁, h1, h2, h3⟩ := hG.approximate (ε / K) (ENNReal.div_pos hε.ne' hK1)
  have hs1 : IsSmooth E (S ∪ S₁) (fun η => F η * G₁ η) fun x η => F η * D₁ x η + D' x η * G₁ η := by
    refine ⟨fun η ζ he => ?_, hF.continuous.mul h1.continuous, fun x =>
      (hF.continuous.mul (h1.continuous_deriv x)).add ((hF.continuous_deriv x).mul h1.continuous),
        fun x hx η => ?_, fun x η hη hp hq => ?_⟩
    · have e1 := hF.dependsOn (fun z hz => he z (by simpa using Or.inl hz) : ∀ z ∈ (S : Set Site), η z = ζ z)
      have e2 := h1.dependsOn (fun z hz => he z (by simpa using Or.inr hz) : ∀ z ∈ (S₁ : Set Site), η z = ζ z)
      simp only [e1, e2]
    · rw [Finset.mem_union, not_or] at hx
      rw [h1.outside x hx.2, hF.outside x hx.1, mul_zero, zero_mul, add_zero]
    · have h4 := (hF.deriv x η hη hp hq).mul (h1.deriv x η hη hp hq)
      rw [Local.swirlAt_zero] at h4
      exact h4.congr_deriv (add_comm _ _)
  have hbF : ∀ᵐ η ∂(shade E ν).toMeasure, ‖F η‖ₑ ≤ ENNReal.ofReal A' := by
    filter_upwards [hae] with η hη
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hA η hη).trans ((le_abs_self A).trans (by simp [A'])))
  have hbD (x) : ∀ᵐ η ∂(shade E ν).toMeasure, ‖D' x η‖ₑ ≤ ENNReal.ofReal |B x| := by
    filter_upwards [hae] with η hη
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hB x η hη).trans (le_abs_self _))
  have hKA : ENNReal.ofReal A' * (ε / K) ≤ ε := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hT)) _).trans_eq ?_
    exact ENNReal.mul_div_cancel hK0 hK1
  refine ⟨S ∪ S₁, _, _, hs1, ?_, ?_⟩
  · refine le_trans ?_ hKA
    refine le_trans ?_ (mul_le_mul_right h2 _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hbF] with η hη
    rw [← mul_sub, eNorm_mul]
    exact mul_le_mul_left hη _
  · have hterm (x : Site) : ∫⁻ η, ‖(F η * D x η + D' x η * G η) - (F η * D₁ x η + D' x η * G₁ η)‖ₑ
        ∂(shade E ν).toMeasure ≤ ENNReal.ofReal A' * ∫⁻ η, ‖D x η - D₁ x η‖ₑ ∂(shade E ν).toMeasure +
          (if x ∈ S then ENNReal.ofReal |B x| else 0) * (ε / K) := by
      have hm : AEMeasurable (fun η => ENNReal.ofReal A' * ‖D x η - D₁ x η‖ₑ) (shade E ν).toMeasure :=
        ((hG.measurable_deriv x).sub
          (integrable_covered ν (h1.continuous_deriv x)).aestronglyMeasurable).eNorm.const_mul _
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right h2 _))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (by
        split_ifs <;> simp), ← lintegral_add_left' hm]
      refine lintegral_mono_ae ?_
      filter_upwards [hbF, hbD x] with η hη1 hη2
      have e : (F η * D x η + D' x η * G η) - (F η * D₁ x η + D' x η * G₁ η) =
          F η * (D x η - D₁ x η) + D' x η * (G η - G₁ η) := by ring
      rw [e]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [eNorm_mul]
        exact mul_le_mul_left hη1 _
      · rw [eNorm_mul]
        refine mul_le_mul_left ?_ _
        split_ifs with hx
        · exact hη2
        · rw [hF.outside x hx, eNorm_zero]
    refine (tsum_le_tsum hterm).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have hsum : ∑' x, (if x ∈ S then ENNReal.ofReal |B x| else 0) = ENNReal.ofReal T := by
      rw [tsum_eq_sum (s := S) (fun x hx => ite_eq_right hx),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    rw [hsum]
    refine (add_le_add (mul_le_mul_right h3 _) le_rfl).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add hA'.le hT]
    exact (ENNReal.mul_div_cancel hK0 hK1).le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
