module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Tail
import Mathlib.Tactic.FieldSimp

/-! Restart at the actual landing radius until the ball of radius `t` has been left. The mass without a first mark in this ball is at most `(r/t)^{-ξ}√(Φ(r)/Φ(t))`, up to a constant which depends only on `ξ`. The potential enters through the two weak scale inequalities alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {x e : Space} {t r l B u ξ C : ℝ}

/-- The radius of a state is at least the initial radius `r`. All radii are
measured in units of `t`. -/
def reach (r t : ℝ) (x : Space) : ℝ := max ‖x‖ r / t

theorem measurable_reach (r t : ℝ) : Measurable (reach r t) :=
  (measurable_norm.max measurable_const).div_const t

/-- The step laws at all rates, one for each constant. -/
def steps (h : Field U W) (c : ℝ≥0) (hc : 0 < c) : Space → ℝ≥0∞ := (h.step hc).choose

theorem steps_step (h : Field U W) (c : ℝ≥0) (hc : 0 < c) : Step U (steps h c hc) c :=
  (h.step hc).choose_spec.1

theorem steps_read (h : Field U W) (c : ℝ≥0) (hc : 0 < c) (x : Space) :
    ∀ᵐ y, W (fun _ => c) x y * c = steps h c hc (y-x) := (h.step hc).choose_spec.2 x

/-- The exits at the scale of the current radius. -/
def exits (h : Field U W) (e : Space) (B r t : ℝ) (hB : 0 < B) (hr : 0 < r) :
    Restart Space Space where
  radius := reach r t
  exit x := leave (steps h (rate U B (max ‖x‖ r)) (rate_pos h.base hB (hr.trans_le (le_max_right _ _))))
    (lower e (max ‖x‖ r) (B*max ‖x‖ r)) (outer (B*max ‖x‖ r)) x
  next _ y := y

theorem Field.tail (hξ : 0 < ξ) : ∃ B C : ℝ, 8 ≤ B ∧ 0 < C ∧
    ∀ {U : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞} {v : Space → ℝ≥0}
      {e : Space} {r t : ℝ}, Field U W → 0 < r → r ≤ t → t ≤ 1 → Shell U B r e v →
        avoid W v t 0 ≤ ENNReal.ofReal (C * (r/t)^(-ξ) * √(size U r / size U t)) := by
  obtain ⟨B,hB,hb⟩ := exists_multiplier hξ 115200
  have hB' : 0 < B := by linarith only [hB]
  refine ⟨B,B+3200,hB,by positivity,?_⟩
  intro U W v e r t h hr hrt ht hv
  have ht' := hr.trans_le hrt
  have hU := h.base
  have hT : 0 < size U t := hU.scale.pos ht'
  let Ψ := fun u => size U (t*u) / size U t
  have hΨ : Scale Ψ := size_scale hU ht'
  have hone : Ψ 1 = 1 := by
    change size U (t*1) / size U t = 1
    rw [mul_one,div_self hT.ne']
  let P := exits h e B r t hB' hr
  have hrad (x : Space) : r/t ≤ P.radius x := div_le_div_of_nonneg_right (le_max_right _ _) ht'.le
  have hval (x : Space) : t * P.radius x = max ‖x‖ r := mul_div_cancel₀ _ ht'.ne'
  have hval' (x : Space) : t * (B*P.radius x) = B*max ‖x‖ r := by rw [mul_left_comm,hval]
  have hroot (x : Space) : √(Ψ (P.radius x) * Ψ (B*P.radius x)) =
      √(size U (max ‖x‖ r) * size U (B*max ‖x‖ r)) / size U t := by
    change √(size U (t*P.radius x) / size U t * (size U (t*(B*P.radius x)) / size U t)) = _
    rw [hval,hval',div_mul_div_comm,Real.sqrt_div' _ (mul_self_nonneg _),Real.sqrt_mul_self hT.le]
  have htail : P.Tail Ψ (r/t) B 115200 := by
    refine ⟨fun x _ _ => (measurable_reach r t).aemeasurable,fun x _ _ => ?_,fun x _ _ w hw => ?_⟩
    · filter_upwards [leave_ae (measurable_outer (B*max ‖x‖ r))] with y hy
      change B*(max ‖x‖ r/t) ≤ max ‖y‖ r/t
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((show B*max ‖x‖ r ≤ ‖y‖ from hy).trans (le_max_left _ _)) ht'.le
    · have hl : 0 < max ‖x‖ r := hr.trans_le (le_max_right _ _)
      have hw' : B*max ‖x‖ r ≤ t*w := by
        rw [← hval' x]
        exact mul_le_mul_of_nonneg_left hw ht'.le
      have hh := (steps_step h _ (rate_pos hU hB' hl)).stage_tail hU hB hl hv.unit
        (le_max_left ‖x‖ r) hw'
      have hs : {y | w ≤ P.radius (P.next x y)} ⊆ {y : Space | t*w ≤ ‖y‖} := by
        intro y hy
        have hy' : w ≤ max ‖y‖ r/t := hy
        rw [le_div_iff₀ ht',mul_comm] at hy'
        rcases le_max_iff.mp hy' with h' | h'
        · exact h'
        · exfalso
          have h₁ := le_max_right ‖x‖ r
          have h₂ := mul_le_mul_of_nonneg_right hB hl.le
          linarith only [h₁,h₂,hw',h',hr]
      refine (measure_mono hs).trans (hh.trans_eq (congrArg ENNReal.ofReal ?_))
      rw [hroot]
      change _ = _ / (size U (t*w) / size U t)
      field_simp
  have hF := htail.iterate hΨ (Q := B+3200) (D := 1600) (div_pos hr ht') (by linarith only [hB]) hξ.le
    (by norm_num) hb (by norm_num) (by positivity) (by rw [hone,Real.sqrt_one]; linarith only)
    (by rw [hone,Real.sqrt_one]; linarith only [hB]) (beyond W v t) (fun x _ _ => beyond_le x)
    (fun x _ hx => ?_) 0 (hrad 0)
  · have h₀ : P.radius 0 = r/t := by
      change max ‖(0:Space)‖ r/t = r/t
      rw [norm_zero,max_eq_right hr.le]
    rw [h₀,weight_of_le _ _ ((div_le_one ht').mpr hrt)] at hF
    have hz : beyond W v t 0 = avoid W v t 0 :=
      ite_eq_right (by rw [norm_zero]; exact not_le.mpr ht')
    rw [hz] at hF
    refine hF.trans_eq (congrArg ENNReal.ofReal ?_)
    change (B+3200)*((r/t)^(-ξ)*√(size U (t*(r/t)) / size U t)) = _
    rw [mul_div_cancel₀ _ ht'.ne',mul_assoc]
  · have hl : 0 < max ‖x‖ r := hr.trans_le (le_max_right _ _)
    have hx' : B*max ‖x‖ r ≤ t := by
      rw [← hval' x]
      exact mul_le_of_le_one_right ht'.le hx
    have hn : ‖x‖ < t := by
      have h₁ := le_max_left ‖x‖ r
      have h₂ := mul_le_mul_of_nonneg_right hB hl.le
      linarith only [h₁,h₂,hx',hl]
    have hp := rate_pos hU hB' hl
    refine (ite_eq_right (not_le.mpr hn)).le.trans ((h.stage (steps_step h _ hp) (steps_read h _ hp)
      hv hB hr (le_max_right ‖x‖ r) (le_max_left ‖x‖ r) hx' ht).trans_eq ?_)
    rw [hroot,mul_div_assoc]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
