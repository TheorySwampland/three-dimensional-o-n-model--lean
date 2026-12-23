module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Field

/-! The one-step inequality at a chosen constant rate. The event that the first mark is not found in a ball is compared to one step of the walk. The walk stops where the given rate exceeds the constant. Outside the ball the given rate must not exceed it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {U k : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {c : ℝ≥0} {x : Space} {t : ℝ} {R : Set Space}

/-- The mass which carries no first mark in the ball. This includes every
path which is killed or has its first mark outside. -/
def avoid (W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞) (v : Space → ℝ≥0) (t : ℝ) (x : Space) :
    ℝ≥0∞ := 1 - ∫⁻ y in ball 0 t, W v x y * v y

def beyond (W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞) (v : Space → ℝ≥0) (t : ℝ) (y : Space) :
    ℝ≥0∞ := by
  classical exact if t ≤ ‖y‖ then 1 else avoid W v t y

theorem avoid_le (x : Space) : avoid W v t x ≤ 1 := tsub_le_self

theorem beyond_le (y : Space) : beyond W v t y ≤ 1 := by
  unfold beyond
  split
  · exact le_rfl
  · exact avoid_le y

theorem Field.measurable_avoid (h : Field U W) (hv : Admissible v) (t : ℝ) :
    Measurable (avoid W v t) :=
  measurable_const.sub (Measurable.lintegral_prod_right'
    (f := fun p : Space × Space => W v p.1 p.2 * v p.2)
    ((h.measurable v hv).mul (hv.1.coe_nnreal_ennreal.comp measurable_snd)))

theorem Field.measurable_beyond (h : Field U W) (hv : Admissible v) (t : ℝ) :
    Measurable (beyond W v t) := by
  classical
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm) measurable_const
    (h.measurable_avoid hv t)

theorem Field.avoid_add (h : Field U W) (hv : Admissible v) (t : ℝ) (x : Space) :
    avoid W v t x + ∫⁻ y in ball 0 t, W v x y * v y = 1 :=
  tsub_add_cancel_of_le ((setLIntegral_le_lintegral _ _).trans (h.total v hv x))

theorem Field.compare (h : Field U W) (hv : Admissible v)
    (hk : ∀ x, ∀ᵐ y, W (fun _ => c) x y * c = k (y-x))
    (ho : ∀ y, t ≤ ‖y‖ → v y ≤ c) (hr : ∀ y, v y < c ∨ t ≤ ‖y‖ → y ∈ R) (x : Space) :
    avoid W v t x ≤ (1 - ∫⁻ y, k y) + average k (R.indicator (beyond W v t)) x := by
  let V := fun z => max (v z) c
  have hV : Admissible V := hv.max (admissible_const c)
  have hc := admissible_const c
  let g := fun x => ∫⁻ y in ball 0 t, W v x y * v y
  let f := (ball (0:Space) t).indicator fun y => (v y : ℝ≥0∞)
  have hf : Measurable f := hv.1.coe_nnreal_ennreal.indicator measurableSet_ball
  have hg (x : Space) : (∫⁻ y, W v x y * f y) = g x := by
    unfold g
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0:Space) t
    · simp only [f,indicator_of_mem hy]
    · simp only [f,indicator_of_notMem hy,mul_zero]
  have hl := h.expand hv hV (fun z => le_max_left _ _) x hf
  simp only [hg] at hl
  have hsum := h.expand hc hV (fun z => le_max_right _ _) x (f := fun _ => (c:ℝ≥0∞)) measurable_const
  have hu : (∫⁻ y, W (fun _ => c) x y * c) ≤ ∫⁻ y, W V x y * V y := by
    rw [hsum]
    have hh : Measurable fun y => W V x y * (c:ℝ≥0∞) := (h.start hV x).mul_const _
    refine (add_le_add le_rfl (lintegral_mono fun z =>
      mul_le_of_le_one_right' (h.total _ hc z))).trans_eq ?_
    rw [← lintegral_add_left hh]
    refine lintegral_congr fun y => ?_
    rw [← mul_add,← ENNReal.coe_add,add_tsub_cancel_of_le (le_max_right (v y) c)]
  let r := fun y => ((ball (0:Space) t)ᶜ.indicator (fun y => (v y : ℝ≥0∞)) y) +
    (V y - v y : ℝ≥0) * avoid W v t y
  have hr' (y : Space) : r y ≤ c * R.indicator (beyond W v t) y := by
    by_cases hy : t ≤ ‖y‖
    · have hb : y ∈ (ball (0:Space) t)ᶜ := fun hh => not_lt.mpr hy (mem_ball_zero_iff.mp hh)
      have he : V y = c := max_eq_right (ho y hy)
      simp only [r,indicator_of_mem hb,indicator_of_mem (hr y (.inr hy)),beyond,ite_eq_left hy,mul_one,he]
      refine (add_le_add le_rfl (mul_le_of_le_one_right' (avoid_le y))).trans_eq ?_
      rw [← ENNReal.coe_add,add_tsub_cancel_of_le (ho y hy)]
    · have hb : y ∉ (ball (0:Space) t)ᶜ := fun hh => hh (mem_ball_zero_iff.mpr (not_le.mp hy))
      simp only [r,indicator_of_notMem hb,zero_add]
      rcases lt_or_ge (v y) c with hc' | hc'
      · simp only [indicator_of_mem (hr y (.inl hc')),beyond,ite_eq_right hy]
        rw [show V y = c from max_eq_right hc'.le]
        exact mul_le_mul_left (ENNReal.coe_le_coe.mpr tsub_le_self) _
      · rw [show V y = v y from max_eq_left hc',tsub_self,ENNReal.coe_zero,zero_mul]
        exact zero_le
  have hsplit (y : Space) : (V y : ℝ≥0∞) = f y + (V y - v y : ℝ≥0) * g y + r y := by
    have hv' : f y + (ball (0:Space) t)ᶜ.indicator (fun y => (v y : ℝ≥0∞)) y = v y :=
      congrFun (indicator_self_add_compl (ball (0:Space) t) fun y => (v y : ℝ≥0∞)) y
    calc
      (V y : ℝ≥0∞) = v y + (V y - v y : ℝ≥0) * (avoid W v t y + g y) := by
        rw [h.avoid_add hv t y,mul_one,← ENNReal.coe_add,add_tsub_cancel_of_le (le_max_left _ _)]
      _ = _ := by
        rw [← hv']
        unfold r
        ring
  have hW : Measurable fun y => W V x y * f y := (h.start hV x).mul hf
  have hgm : Measurable g := Measurable.lintegral_prod_right'
    (f := fun p : Space × Space => W v p.1 p.2 * v p.2)
    ((h.measurable v hv).mul (hv.1.coe_nnreal_ennreal.comp measurable_snd))
  have hG : Measurable fun y => W V x y * ((V y - v y : ℝ≥0) * g y) :=
    (h.start hV x).mul ((hV.1.sub hv.1).coe_nnreal_ennreal.mul hgm)
  have ht : (∫⁻ y, W V x y * V y) = g x + ∫⁻ y, W V x y * r y := by
    rw [hl]
    simp only [mul_assoc]
    have hs : Measurable fun y => W V x y * f y + W V x y * ((V y - v y : ℝ≥0) * g y) := hW.add hG
    rw [← lintegral_add_left hW,← lintegral_add_left hs]
    exact lintegral_congr fun y => by rw [hsplit y,mul_add,mul_add]
  have hfinal : (∫⁻ y, W V x y * r y) ≤ average k (R.indicator (beyond W v t)) x := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.mono hc hV (fun z => le_max_right _ _) x,hk x] with y hy he
    refine (mul_le_mul' hy (hr' y)).trans_eq ?_
    rw [← mul_assoc,he]
  have hθ : (∫⁻ y, k y) = ∫⁻ y, W (fun _ => c) x y * c := by
    rw [lintegral_congr_ae (hk x),lintegral_sub_right_eq_self k x]
  have hθ' : (∫⁻ y, k y) ≤ 1 := hθ.le.trans (h.total _ hc x)
  refine tsub_le_iff_right.mpr ?_
  refine (tsub_add_cancel_of_le hθ').symm.le.trans ?_
  rw [add_assoc,add_comm (average k _ x)]
  exact add_le_add le_rfl (hθ.le.trans (hu.trans (ht.le.trans (add_le_add le_rfl hfinal))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
