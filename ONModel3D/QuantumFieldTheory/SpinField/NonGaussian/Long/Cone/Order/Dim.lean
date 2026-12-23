module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Ball

/-! After one more window and one more potential the terminal window seen through a small window is uniformly small. It is small away from the small window, and bounded near it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Metric
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

variable {G h φ Ψ : Space → ℝ} {ρ₀ ρ δ e C₀ : ℝ}

/-- The double potential of the terminal window seen through a small window is at most e. -/
def Dim (G φ h : Space → ℝ) (ρ : ℝ) (Ψ : Space → ℝ) (e : ℝ) : Prop :=
  ∀ p x, ‖x‖ ≤ ρ → pot G (fun y => φ y * pot G (fun b => h b * Ψ (p-b)) y) x ≤ e

/-- On small scales the double potential is uniformly small. -/
theorem Regular.dim (hG : Regular G) (hφ : Window φ ρ) (hh : Window h ρ) (C₀ : ℝ) (he : 0 < e) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ Ψ, δ ≤ δ₁ → Focus G C₀ Ψ δ → Dim G φ h ρ Ψ e := by
  obtain ⟨P,hP,hp⟩ := Window.bounded hφ
  obtain ⟨H,hH,hb⟩ := Window.bounded hh
  have hC : 0 < |C₀| + 1 := by positivity
  obtain ⟨r,hr,hs⟩ := hG.small_ball ρ (ε := ENNReal.ofReal (e/2/(P*(H*(|C₀|+1)))))
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨B,hB,hBr⟩ := hG.away (r/2) (2*ρ) (half_pos hr)
  set I := ∫⁻ z in closedBall (0:Space) (2*ρ), ENNReal.ofReal (G z)
  have hI : I ≠ ⊤ := (hG.integrable (2*ρ)).lintegral_lt_top.ne
  obtain ⟨δ₂,hδ₂,hm⟩ := hG.mass_small (e := e/2/(P*(B*H)*(I.toReal+1))) (by positivity)
  refine ⟨min (r/2) δ₂,lt_min (half_pos hr) hδ₂,fun δ Ψ hδ hΨ p x hx => ?_⟩
  have hw := hΨ.window
  have hmass := hm δ Ψ (hδ.trans (min_le_right _ _)) hΨ
  have hmass₀ : 0 ≤ ∫ z, Ψ z := integral_nonneg hw.nonneg
  have hhp : Window (fun b => h b * Ψ (p-b)) ρ :=
    Window.mul hh (hw.continuous.comp (continuous_const.sub continuous_id)) fun _ => hw.nonneg _
  have hF₀ := hG.pot_nonneg hhp.nonneg
  set F := pot G fun b => h b * Ψ (p-b)
  set c := B*H*∫ z, Ψ z
  have hc : 0 ≤ c := by positivity
  have hfar (y : Space) (hy : ‖y‖ ≤ ρ) (hyp : y ∉ ball p r) : F y ≤ c := by
    have hi : Integrable fun b => Ψ (p-b) := (Window.integrable hw).comp_sub_left p
    calc F y ≤ ∫ b, B*H*Ψ (p-b) := by
          refine integral_mono (hG.shift hhp.continuous (Window.compact hhp) y) (hi.const_mul _)
            fun b => ?_
          by_cases hb₁ : ρ < ‖b‖
          · simp only [hh.outside b hb₁,zero_mul,mul_zero]
            exact mul_nonneg (by positivity) (hw.nonneg _)
          by_cases hb₂ : δ < ‖p-b‖
          · simp only [hw.outside _ hb₂,mul_zero,le_refl]
          have h₁ : r/2 ≤ ‖y-b‖ := by
            rw [mem_ball,dist_eq_norm,not_lt] at hyp
            have := norm_sub_norm_le (y-p) (b-p)
            rw [sub_sub_sub_cancel_right,norm_sub_rev b p] at this
            linarith only [this,hyp,not_lt.mp hb₂,hδ,min_le_left (r/2) δ₂]
          have h₂ : ‖y-b‖ ≤ 2*ρ := by linarith only [norm_sub_le y b,hy,not_lt.mp hb₁]
          have hk := mul_le_mul (hBr _ h₁ h₂) (hb b) (hh.nonneg b) hB.le
          have := mul_le_mul_of_nonneg_right hk (hw.nonneg (p-b))
          simp only
          linarith only [this]
      _ = c := by rw [integral_const_mul,integral_sub_left_eq_self Ψ volume p]
  have hnear (y : Space) : F y ≤ H*(|C₀|+1) := (hΨ.cap_product hG hh hb p y).trans (by
    gcongr
    linarith only [le_abs_self C₀])
  have hstep : Window (fun y => φ y * F y) ρ :=
    Window.mul hφ (hG.pot_continuous hhp.continuous (Window.compact hhp)) hF₀
  refine (ENNReal.ofReal_le_ofReal_iff he.le).mp ?_
  rw [pot,ofReal_integral_eq_lintegral_ofReal (hG.shift hstep.continuous (Window.compact hstep) x)
    (.of_forall fun y => mul_nonneg (hG.nonneg _) (hstep.nonneg y))]
  have hpoint (y : Space) : ENNReal.ofReal (G (x-y) * (φ y * F y)) ≤
      ENNReal.ofReal (P*(H*(|C₀|+1))) * (ball p r ∩ closedBall (0:Space) ρ).indicator
        (fun y => ENNReal.ofReal (G (x-y))) y + ENNReal.ofReal (P*c) *
          (closedBall (0:Space) ρ).indicator (fun y => ENNReal.ofReal (G (x-y))) y := by
    by_cases hy : ‖y‖ ≤ ρ
    · have hy' : y ∈ closedBall (0:Space) ρ := by simpa using hy
      rw [Set.indicator_of_mem hy']
      by_cases hyp : y ∈ ball p r
      · rw [Set.indicator_of_mem (show y ∈ ball p r ∩ closedBall (0:Space) ρ from ⟨hyp,hy'⟩),mul_comm (G (x-y)),
          ENNReal.ofReal_mul (mul_nonneg (hφ.nonneg y) (hF₀ y))]
        refine le_add_of_le_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        exact mul_le_mul (hp y) (hnear y) (hF₀ y) hP.le
      · rw [mul_comm (G (x-y)),ENNReal.ofReal_mul (mul_nonneg (hφ.nonneg y) (hF₀ y))]
        refine le_add_of_le_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        exact mul_le_mul (hp y) (hfar y hy hyp) (hF₀ y) hP.le
    · rw [hφ.outside y (not_le.mp hy),zero_mul,mul_zero,ENNReal.ofReal_zero]
      exact zero_le
  have hG' : Measurable fun y => ENNReal.ofReal (G (x-y)) :=
    (hG.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hA : MeasurableSet (ball p r ∩ closedBall (0:Space) ρ) :=
    measurableSet_ball.inter measurableSet_closedBall
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left ((hG'.indicator hA).const_mul _),lintegral_const_mul _ (hG'.indicator hA),
    lintegral_const_mul _ (hG'.indicator measurableSet_closedBall),lintegral_indicator hA,
    lintegral_indicator measurableSet_closedBall]
  have hwhole : ∫⁻ y in closedBall (0:Space) ρ, ENNReal.ofReal (G (x-y)) ≤ I := by
    rw [← lintegral_indicator measurableSet_closedBall]
    simp only [I]
    rw [← lintegral_indicator measurableSet_closedBall,← lintegral_sub_left_eq_self
      (fun z => (closedBall (0:Space) (2*ρ)).indicator (fun z => ENNReal.ofReal (G z)) z) x]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ closedBall (0:Space) ρ
    · have hz : x - y ∈ closedBall (0:Space) (2*ρ) := by
        rw [mem_closedBall,dist_zero_right] at hy ⊢
        linarith only [norm_sub_le x y,hy,hx]
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hI' : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
  calc _ ≤ ENNReal.ofReal (P*(H*(|C₀|+1))) * ENNReal.ofReal (e/2/(P*(H*(|C₀|+1)))) +
        ENNReal.ofReal (P*c) * ENNReal.ofReal (I.toReal+1) := by
        refine add_le_add (mul_le_mul_right (hs p x hx) _) (mul_le_mul_right (hwhole.trans ?_) _)
        rw [hI']
        exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith only)
    _ = ENNReal.ofReal (e/2 + P*c*(I.toReal+1)) := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          mul_div_cancel₀ _ (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal e := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hk : P*c*(I.toReal+1) ≤ e/2 := by
          have h₁ := mul_le_mul_of_nonneg_left hmass
            (by positivity : 0 ≤ P*(B*H)*(I.toReal+1))
          rw [mul_div_cancel₀ _ (by positivity)] at h₁
          simp only [c]
          linarith only [h₁]
        linarith only [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
