module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The quadrant derivatives outside the band are smaller than every power of
the scale, continuity/scalar-variance/equality.md, (5). Here a weight with a
large power of the distance is used, and only its square norm enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade cover amplitude)
open scoped Topology ENNReal

variable {N : ℕ+} {β C CD Cf ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q P R : ℕ} {K : Site → SpinConfiguration N → ℝ} {w : ℝ → ℕ → Finset Site → ℝ}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
  {Δ : (SpinConfiguration N → ℝ) → Finset Site → Site → SpinConfiguration N → ℝ}

/-- The law of the environment is invariant under translations. -/
theorem shade_shift (ht : IsTranslationInvariant ν) (x : Site) :
    MeasurePreserving (fun (η : SpinConfiguration N) y => η (x + y))
      (shade E ν).toMeasure (shade E ν).toMeasure := by
  have hm : Measurable fun (η : SpinConfiguration N) y => η (x + y) :=
    Measurable.of_eval fun y => measurable_pi_apply (x + y)
  have hc : Measurable (cover (N := N) E) := (Color.continuous_cover E).measurable
  refine ⟨hm, ?_⟩
  change (ν.toMeasure.map (cover E)).map _ = ν.toMeasure.map (cover E)
  rw [Measure.map_map hm hc]
  conv_rhs => rw [← (ht x).map_eq, Measure.map_map hc hm]
  rfl

/-- All weights have the same square norm. -/
theorem IsWeight.fits (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν) (x : Site) :
    Fits (shade E ν).toMeasure (K x) √(∫ η, K 0 η ^ 2 ∂(shade E ν).toMeasure) := by
  have h0 : MemLp (K 0) 2 (shade E ν).toMeasure :=
    (memLp_two_iff_integrable_sq (hK.measurable 0).aestronglyMeasurable).mpr (hK.moment 2)
  have he : K x = K 0 ∘ fun (η : SpinConfiguration N) y => η (x + y) := funext (hK.covariant x)
  refine ⟨(hK.measurable x).aestronglyMeasurable, Real.sqrt_nonneg _, le_of_eq ?_⟩
  rw [← eLpNorm_two h0, he]
  exact eLpNorm_comp_measurePreserving h0.aestronglyMeasurable (shade_shift ht x)

/-- The derivatives outside the band. -/
theorem eventually_outside (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hr : IsReading g b) (htu : ∀ (S : Finset Site) (F : SpinConfiguration N → ℝ), Continuous F →
      DependsOn F ((S : Set Site)ᶜ) → IsLoose ν CD S F (Δ F S))
    (hε : 0 < ε) (hw : ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hK : IsWeight E ν K) (hC : 0 ≤ C) (hq : P + 23 ≤ q)
    (hs : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E q C K η)
    {F : ℕ → SpinConfiguration N → ℝ} (hCf : 1 ≤ Cf) (hF : ∀ᶠ R in atTop, IsGood ν (F R) Cf ε R) :
    ∀ᶠ R : ℕ in atTop, ∑' x : ↥(band (extent R) (inset ε R))ᶜ,
      (∫⁻ η, ‖respond β E g (rough β ν (extent R) (w ε R) (F R))
        (blend (extent R) (w ε R) (Δ (F R))) x η‖ₑ ^ 2 ∂(shade E ν).toMeasure) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal ((R:ℝ) ^ (-(P:ℝ))) := by
  let κ := √(∫ η, K 0 η ^ 2 ∂(shade E ν).toMeasure)
  let c := b * C * Cf * κ
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hc1 : 0 ≤ b * C := mul_nonneg hr.pos.le hC
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hc1 (zero_le_one.trans hCf)) hκ
  have hΘ := totalWeight_nonneg
  filter_upwards [hF, hw, eventually_radius hε (P := P + 2) (q := q) (by omega),
    eventually_ge_atTop 1, eventually_rpow_le (a := 0) (b := 1/2) (by norm_num) (c * totalWeight)]
    with R hgood hmix hrad hR hbig
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hset := hgood.setting htu hmix
  let v (x : Site) : ℝ := (Twist.weight x ^ 4)⁻¹
  have hv (x : Site) : 0 ≤ v x := inv_nonneg.mpr (pow_nonneg (Twist.weight_pos x).le 4)
  let d := c * ((R:ℝ) ^ (3/2 : ℝ) * (R:ℝ) ^ (-((P+2 : ℕ):ℝ)))
  have hd : 0 ≤ d := mul_nonneg hc (mul_nonneg (Real.rpow_nonneg hR0.le _) (Real.rpow_nonneg hR0.le _))
  have hx (x : Site) (hx : x ∉ band (extent R) (inset ε R)) :
      (∫⁻ η, ‖respond β E g (rough β ν (extent R) (w ε R) (F R))
        (blend (extent R) (w ε R) (Δ (F R))) x η‖ₑ ^ 2 ∂(shade E ν).toMeasure) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal (d * v x) := by
    obtain ⟨r, hr', hrq⟩ := hrad _ hmix x hx
    let a := b * C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * (Cf * (R:ℝ) ^ (3/2 : ℝ))
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg hc1 (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (zero_le_one.trans hCf) (Real.rpow_nonneg hR0.le _))
    have hm : AEStronglyMeasurable (respond β E g (rough β ν (extent R) (w ε R) (F R))
        (blend (extent R) (w ε R) (Δ (F R))) x) (shade E ν).toMeasure := by
      refine Measurable.aestronglyMeasurable ?_
      have e : respond β E g (rough β ν (extent R) (w ε R) (F R))
          (blend (extent R) (w ε R) (Δ (F R))) x = fun η => ∑ S ∈ live (extent R) (w ε R),
            w ε R S * respond β E g (predict β ν S (F R)) (Δ (F R) S) x η :=
        funext (hset.respond_rough hr x)
      rw [e]
      exact Finset.measurable_sum _ fun S hS => (measurable_respond hβ hr (continuous_predict
        hgood.continuous (hset.exterior S (hset.live_subset hS)))
          (hset.loose S (hset.live_subset hS)).continuous x).const_mul _
    have h1 := ((hK.fits ht x).const_mul a).of_abs_le hm (hs.mono fun η hη =>
      hset.abs_respond_far hr hη hC hK.one_le hgood.sup hr')
    refine h1.root_lintegral_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha]
    have h2 : 0 ≤ (R:ℝ) ^ (3/2 : ℝ) := Real.rpow_nonneg hR0.le _
    calc a * κ = c * (R:ℝ) ^ (3/2 : ℝ) * ((r:ℝ) + 1) ^ (-(q:ℝ)) := by simp only [a, c]; ring
      _ ≤ c * (R:ℝ) ^ (3/2 : ℝ) * ((R:ℝ) ^ (-((P+2 : ℕ):ℝ)) * v x) :=
          mul_le_mul_of_nonneg_left hrq (mul_nonneg hc h2)
      _ = d * v x := by simp only [d]; ring
  have hsum : Summable fun x : Site => d * v x := Twist.summable_inv_four.mul_left d
  calc _ ≤ ∑' x : ↥(band (extent R) (inset ε R))ᶜ, ENNReal.ofReal (d * v x) :=
        tsum_le_tsum fun x : ↥(band (extent R) (inset ε R))ᶜ => hx x.val x.property
    _ ≤ ∑' x : Site, ENNReal.ofReal (d * v x) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective fun x => ENNReal.ofReal (d * v x)
    _ = ENNReal.ofReal (d * totalWeight) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hd (hv x)) hsum, tsum_mul_left]
        rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_zero, mul_one] at hbig
        have e1 : (R:ℝ) ^ (3/2 : ℝ) * (R:ℝ) ^ (-((P+2 : ℕ):ℝ)) * (R:ℝ) ^ (1/2 : ℝ) =
            (R:ℝ) ^ (-(P:ℝ)) := by
          rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
          congr 1
          push_cast
          ring
        rw [← e1]
        have h3 : 0 ≤ (R:ℝ) ^ (3/2 : ℝ) * (R:ℝ) ^ (-((P+2 : ℕ):ℝ)) :=
          mul_nonneg (Real.rpow_nonneg hR0.le _) (Real.rpow_nonneg hR0.le _)
        have h4 := mul_le_mul_of_nonneg_left hbig h3
        change c * _ * totalWeight ≤ _
        linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
