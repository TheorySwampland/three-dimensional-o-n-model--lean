module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Restart

/-! Apply the one-step inequality at the rate of one scale until the walk leaves this scale. The killing is paid by the potential of the ball of radius `t`. The mass without a first mark in that ball is then read at the landing point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {x e : Space} {t r l B u ξ C : ℝ}

/-- One scale for the actual potential kernels. -/
theorem Field.stage (h : Field U W) (hs : Step U k (rate U B l))
    (hk : ∀ x, ∀ᵐ y, W (fun _ => rate U B l) x y * rate U B l = k (y-x))
    (hv : Shell U B r e v) (hB : 8 ≤ B) (hr : 0 < r) (hl : r ≤ l) (hx : ‖x‖ ≤ l)
    (ht : B*l ≤ t) (ht' : t ≤ 1) :
    avoid W v t x ≤ ENNReal.ofReal (1600 * √(size U l * size U (B*l)) / size U t) +
      ∫⁻ y, beyond W v t y ∂leave k (lower e l (B*l)) (outer (B*l)) x := by
  have hU := h.base
  have hb : 0 < B := by linarith only [hB]
  have hl' := hr.trans_le hl
  have hd := mul_pos hb hl'
  have hS := measurable_lower e l (B*l)
  have hT := measurable_outer (B*l)
  have hm := h.measurable_beyond hv.admissible t
  have hm' := h.measurable_avoid hv.admissible t
  have hp : 0 < size U (B*l) := hU.scale.pos hd
  have hc := rate_coe hU hb hl'
  have hmono {y : Space} (hy : B*l ≤ ‖y‖) : B^4 / size U ‖y‖ ≤ B^4 / size U (B*l) :=
    div_le_div_of_nonneg_left (by positivity) hp (hU.scale.mono hd hy)
  have ho (y : Space) (hy : t ≤ ‖y‖) : v y ≤ rate U B l := by
    rw [← NNReal.coe_le_coe,hc]
    have hrt : r ≤ ‖y‖ := by
      refine le_trans ?_ (ht.trans hy)
      nlinarith only [hB,hl,hr,mul_nonneg (show 0 ≤ B-1 by linarith only [hB]) hl'.le]
    exact (hv.upper y hrt).trans (hmono (ht.trans hy))
  have hR (y : Space) (hy : v y < rate U B l ∨ t ≤ ‖y‖) :
      y ∈ lower e l (B*l) ∪ outer (B*l) := by
    by_cases hn : B*l ≤ ‖y‖
    · exact .inr hn
    push Not at hn
    rcases hy with hy | hy
    · refine .inl ⟨hn,?_⟩
      by_contra! hh
      have hh' : 2*l ≤ ⟪e,y⟫ := hh
      have hyl : 2*l ≤ ‖y‖ := hh'.trans ((real_inner_le_norm e y).trans_eq (by rw [hv.unit,one_mul]))
      have hyp : 0 < ‖y‖ := by linarith only [hyl,hl']
      have := hv.lower y (by linarith only [hyl,hl]) (hn.le.trans (ht.trans ht')) (by
        refine le_trans ?_ hh'
        rw [div_le_iff₀ hb]
        linarith only [hn])
      rw [← NNReal.coe_lt_coe,hc] at hy
      refine absurd (hy.trans_le ?_) (lt_irrefl _)
      refine le_trans ?_ this
      exact div_le_div_of_nonneg_left (by positivity) (hU.scale.pos hyp) (hU.scale.mono hyp hn.le)
    · exact absurd (ht.trans hy) (not_le.mpr hn)
  have hstay := hs.stage_stay hU (by linarith only [hB]) hl' hv.unit hx
  have hh := leave_bound hs.measurable hS hT hm' avoid_le hm (x := x)
    (r := 1 - ∫⁻ y, k y) (fun z => ?_) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hstay)
  · refine hh.trans (add_le_add ?_ le_rfl)
    have hkill := hs.killing hU ENNReal.coe_ne_top t
    have htp : 0 < size U t := hU.scale.pos (hd.trans_le ht)
    rw [rate_mass hU hb hl'] at hkill
    have hq : 0 < B^4 / size U (B*l) * size U t := by positivity
    rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hq).ne')
      (.inl ENNReal.ofReal_ne_top)] at hkill
    have hone : 1 / ENNReal.ofReal (B^4 / size U (B*l) * size U t) =
        ENNReal.ofReal (1 / (B^4 / size U (B*l) * size U t)) := by
      rw [ENNReal.ofReal_div_of_pos hq,ENNReal.ofReal_one]
    refine (mul_le_mul' (hkill.trans_eq hone) hstay).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  · refine (h.compare hv.admissible hk ho hR z).trans_eq ?_
    rw [← split_average hs.measurable hS hm (lower_outer e l (B*l)),add_assoc]
    congr 1
    rw [add_comm]
    congr 2
    funext y
    by_cases hy : y ∈ lower e l (B*l)
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      exact ite_eq_right (not_le.mpr (hy.1.trans_le ht))
    · rw [indicator_of_notMem hy,indicator_of_notMem hy]

theorem size_scale (hU : Decreasing U) (ht : 0 < t) :
    Scale fun u => size U (t*u) / size U t := by
  have hp : 0 < size U t := hU.scale.pos ht
  refine ⟨fun u hu => div_pos (hU.scale.pos (mul_pos ht hu)) hp,fun u w hu hw => ?_⟩
  rw [div_div_div_cancel_right₀ hp.ne']
  have hh := hU.scale.ratio (mul_pos ht hu) (mul_le_mul_of_nonneg_left hw ht.le)
  rwa [mul_div_mul_left _ _ ht.ne'] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
