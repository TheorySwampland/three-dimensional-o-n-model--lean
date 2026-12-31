module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Change
import Mathlib.Tactic.Linarith

/-! Integrate a bound on vertical slices. The majorants are
chosen separately for each latitude and are never assumed to be
jointly measurable. Only the given representative is integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

variable {η f g : ℝ × ℝ → ℝ} {a K θ : ℝ}

theorem line (h : Bow.Bounds a f) (ht : θ ∈ belt) (hs : tsupport η ⊆ patch)
    (hK : ∀ z, |η z| ≤ K) (hg : ∀ᵐ r : ℝ, g (θ,r) = η (θ,r)*f (θ,r)) :
    ‖∫ r, g (θ,r)‖ ≤ K*a := by
  obtain ⟨v,hi,hl,he⟩ := h θ ht
  have hm : MeasurableSet widths := measurableSet_Ioo
  have hp : 0 ≤ K := (abs_nonneg _).trans (hK (θ,0))
  have hh : ∀ᵐ r : ℝ, ‖g (θ,r)‖ ≤ K*widths.indicator v r := by
    filter_upwards [hg,(ae_restrict_iff' hm).mp he] with r hr hv
    rw [hr,Real.norm_eq_abs,abs_mul]
    by_cases hw : r ∈ widths
    · rw [indicator_of_mem hw]
      exact mul_le_mul (hK _) (hv hw) (abs_nonneg _) hp
    have hz : (θ,r) ∉ tsupport η := fun he => hw (hs he).2
    rw [indicator_of_notMem hw,image_eq_zero_of_notMem_tsupport hz,abs_zero,zero_mul,mul_zero]
  refine (norm_integral_le_of_norm_le ((hi.integrable_indicator hm).const_mul K) hh).trans ?_
  rw [integral_const_mul,integral_indicator hm]
  exact mul_le_mul_of_nonneg_left hl hp

theorem integrate (h : Bow.Bounds a f) (hs : tsupport η ⊆ patch)
    (hK : ∀ z, |η z| ≤ K) (hi : Integrable g)
    (hg : ∀ θ : ℝ, ∀ᵐ r : ℝ, g (θ,r) = η (θ,r)*f (θ,r)) :
    ‖∫ z, g z‖ ≤ volume.real belt * (K*a) := by
  have hm : MeasurableSet belt := measurableSet_Ioo
  have hl : Integrable (belt.indicator fun _ => K*a) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  refine (norm_integral_le_of_norm_le hl (.of_forall fun θ => ?_)).trans_eq ?_
  · by_cases ht : θ ∈ belt
    · rw [indicator_of_mem ht]
      exact line h ht hs hK (hg θ)
    have hh : (∫ r, g (θ,r)) = 0 := by
      rw [integral_congr_ae (hg θ)]
      simp only [vanishes hs ht,zero_mul,integral_zero]
    rw [hh,norm_zero,indicator_of_notMem ht]
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul]

theorem vanishing {u : ℕ → ℝ} {q r f : ℕ → ℝ × ℝ → ℝ} {y : ℝ}
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hh : Tendsto u atTop (𝓝 0)) (hf : ∀ᶠ j in atTop, Bow.Bounds (u j) (f j))
    (hq : ∀ᶠ j in atTop, Integrable (q j)) (hr : ∀ᶠ j in atTop, Integrable (r j))
    (he : ∀ᶠ j in atTop, ∀ θ : ℝ, ∀ᵐ v : ℝ,
      q j (θ,v) - r j (θ,v) = η (θ,v)*f j (θ,v))
    (ht : Tendsto (fun j => ∫ z, r j z) atTop (𝓝 y)) :
    Tendsto (fun j => ∫ z, q j z) atTop (𝓝 y) := by
  obtain ⟨K,_,hK⟩ := Latitude.test_bound hw
  have hl := (hh.const_mul K).const_mul (volume.real belt)
  rw [mul_zero,mul_zero] at hl
  have hz : Tendsto (fun j => (∫ z, q j z) - ∫ z, r j z) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [hf,hq,hr,he] with j hf hq hr he
    rw [← integral_sub hq hr]
    exact integrate hf hs hK (hq.sub hr) he
  have hh := hz.add ht
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
