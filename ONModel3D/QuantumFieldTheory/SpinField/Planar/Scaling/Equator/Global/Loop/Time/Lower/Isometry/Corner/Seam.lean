module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic

/-! Two arc means at the unit circle and the logarithmic rectangle
that controls a seam between analytic charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Complex MeasureTheory Metric Set

def arcMean (f : ℂ → ℂ) (θ ψ : ℝ) : ℂ :=
  (∫ t : ℝ in θ..ψ, f (Complex.exp ((t:ℂ)*Complex.I))) / (2*(Real.pi:ℂ))

theorem arcMean_add {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (θ : ℝ) :
    arcMean f (-θ) θ + arcMean f θ (2*Real.pi-θ) = f 0 := by
  have hu : Continuous (fun t : ℝ => f (Complex.exp ((t:ℂ)*Complex.I))) :=
    hf.comp_continuous (by fun_prop) fun t => by
      rw [mem_closedBall,dist_zero_right,Complex.norm_exp_ofReal_mul_I]
  have hm : Real.circleAverage f 0 1 = f 0 :=
    circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty
      (by simpa only [abs_one] using hf) fun z hz =>
        hd.differentiableAt (isOpen_ball.mem_nhds (by simpa only [abs_one] using hz.1))
  rw [Real.circleAverage_eq_integral_add (-θ),
    intervalIntegral.integral_comp_add_right (fun t => f (circleMap 0 1 t)),zero_add] at hm
  simp only [circleMap_zero,ofReal_one,one_mul,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm
      ((2*(Real.pi:ℂ))⁻¹)] at hm
  rw [arcMean,arcMean,← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
  simpa only [sub_eq_add_neg,div_eq_mul_inv] using hm

theorem seam {θ r : ℝ} (ht : 0 < θ) (_ht' : θ < Real.pi) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (b : ℝ), 0 ≤ b →
      ContinuousOn f (closedBall 0 1) → DifferentiableOn ℂ f (ball 0 1) →
      (∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ b) →
      (∀ x ∈ Icc r 1, ∀ t ∈ ({-θ,θ}:Set ℝ), ‖f ((x:ℂ)*Complex.exp ((t:ℂ)*Complex.I))‖ ≤ b) →
      ‖arcMean f (-θ) θ‖ ≤ C*b := by
  have hl : Real.log r < 0 := Real.log_neg hr hr'
  let C := (θ-(-θ)+(0-Real.log r)+(0-Real.log r))/(2*Real.pi)
  refine ⟨C,div_pos (by linarith only [ht,hl]) (by positivity),?_⟩
  intro f b _ hf hd hinner hsides
  let g := f ∘ Complex.exp
  let H (t : ℝ) := ∫ x : ℝ in Real.log r..0, g ((x:ℂ)+(t:ℂ)*Complex.I)
  let V (x : ℝ) := ∫ t : ℝ in -θ..θ, g ((x:ℂ)+(t:ℂ)*Complex.I)
  have hθ : -θ ≤ θ := by linarith only [ht]
  have hrect : H (-θ) - H θ + Complex.I * V 0 - Complex.I * V (Real.log r) = 0 := by
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      g ⟨Real.log r,-θ⟩ ⟨0,θ⟩ ?_ ?_
    · apply hf.comp Complex.continuous_exp.continuousOn
      intro z hz
      have hz' := (mem_reProdIm.mp hz).1
      change z.re ∈ uIcc (Real.log r) 0 at hz'
      rw [uIcc_of_le hl.le] at hz'
      rw [mem_closedBall,dist_zero_right,Complex.norm_exp,← Real.exp_zero]
      exact Real.exp_le_exp.mpr hz'.2
    · apply hd.comp Complex.differentiable_exp.differentiableOn
      intro z hz
      have hz' := (mem_reProdIm.mp hz).1
      change z.re ∈ Ioo (min (Real.log r) 0) (max (Real.log r) 0) at hz'
      rw [max_eq_right hl.le] at hz'
      rw [mem_ball,dist_zero_right,Complex.norm_exp,← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hz'.2
  have hH (t : ℝ) (ht' : t ∈ ({-θ,θ}:Set ℝ)) : ‖H t‖ ≤ b*(0-Real.log r) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hl.le)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hl.le] at hx
    have hx' : Real.exp x ∈ Icc r 1 := by
      rw [← Real.exp_log hr]
      exact ⟨Real.exp_le_exp.mpr hx.1.le,(Real.exp_le_exp.mpr hx.2).trans_eq Real.exp_zero⟩
    simpa only [g,Function.comp_apply,Complex.exp_add,← Complex.ofReal_exp] using
      hsides (Real.exp x) hx' t ht'
  have hV : ‖V (Real.log r)‖ ≤ b*(θ-(-θ)) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hθ)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hinner _ ?_
    simp [Complex.norm_exp,Real.exp_log hr]
  have hs₁ := hH (-θ) (by simp)
  have hs₂ := hH θ (by simp)
  have hEq : Complex.I * V 0 = (Complex.I * V (Real.log r) + H θ) - H (-θ) := by
    linear_combination hrect
  have hAl : ‖V 0‖ ≤ b*(θ-(-θ))+b*(0-Real.log r)+b*(0-Real.log r) := calc
    _ = ‖Complex.I * V 0‖ := by rw [norm_mul,norm_I,one_mul]
    _ = ‖(Complex.I * V (Real.log r) + H θ) - H (-θ)‖ := by rw [hEq]
    _ ≤ ‖Complex.I * V (Real.log r) + H θ‖ + ‖H (-θ)‖ := norm_sub_le _ _
    _ ≤ (‖V (Real.log r)‖ + ‖H θ‖) + ‖H (-θ)‖ := by
      simpa only [norm_mul,norm_I,one_mul] using
        add_le_add (norm_add_le (Complex.I * V (Real.log r)) (H θ)) (le_refl ‖H (-θ)‖)
    _ ≤ _ := add_le_add (add_le_add hV hs₂) hs₁
  have hmean : arcMean f (-θ) θ = V 0 / (2*(Real.pi:ℂ)) := by
    simp [arcMean,V,g]
  have hnorm : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos]
    positivity
  rw [hmean,norm_div,hnorm]
  calc
    _ ≤ (b*(θ-(-θ))+b*(0-Real.log r)+b*(0-Real.log r))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hAl (by positivity)
    _ = C*b := by dsimp only [C]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
