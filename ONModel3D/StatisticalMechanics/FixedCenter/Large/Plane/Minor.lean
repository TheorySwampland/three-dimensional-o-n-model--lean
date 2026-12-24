module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Charged
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Ring

/-! Two equal charges with arbitrary signed site weights are dominated by the
square of one charge in a real field along the plane,
longitudinal-zero/balance.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open LeeYang MeasureTheory

variable {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {U : (I → Spin N) → ℝ}

theorem signal_null (haj : a ≠ j) (v : I → ℝ) (σ : I → Spin N) :
    signal a (null a j v) σ =
      (projection v j σ : ℂ) - Complex.I * (projection v a σ : ℂ) := by
  rw [null,signal_add,signal_projection,signal_projection]
  simp [phase,haj.symm,sub_eq_add_neg]

/-- The signed matrix inequality for one plane. The field `h` may have any real
components outside the plane and nonnegative components along `j`. -/
theorem Charged.square_sub_le (hU : Charged a j U) (haj : a ≠ j) {h : I → Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i j) (v : I → ℝ) :
    mean (fun σ => U σ + linearField a h σ)
        (fun σ => (projection v j σ)^2 - (projection v a σ)^2) ≤
      (mean (fun σ => U σ + linearField a h σ) (projection v j))^2 := by
  let H (σ : I → Spin N) := U σ + linearField a h σ
  let x := coeffField a h
  have hx (i : I) : |x (some (i,a))| ≤ x (some (i,j)) := by
    simpa [x,coeffField,haj.symm] using hh i
  have hc := hU.concave haj (x := x) rfl hx v
  have hH : Continuous H := hU.1.add (continuous_linearField a h)
  have hw (σ : I → Spin N) : weight a x U σ = (Real.exp (H σ) : ℂ) := by
    rw [weight,signal_coeffField,← Complex.ofReal_exp,← Complex.ofReal_mul,← Real.exp_add]
  let X := projection (N := N) v j
  let Y := projection (N := N) v a
  have hX : Continuous X := continuous_projection v j
  have hY : Continuous Y := continuous_projection v a
  have hi (F : (I → Spin N) → ℝ) (hF : Continuous F) :
      Integrable (fun σ => F σ * Real.exp (H σ)) (prior I N) :=
    (hF.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hci (F : (I → Spin N) → ℝ) (hF : Continuous F) :
      Integrable (fun σ => ((F σ * Real.exp (H σ) : ℝ) : ℂ)) (prior I N) := (hi F hF).ofReal
  have h1 : (∫ σ, signal a (null a j v) σ * weight a x U σ ∂prior I N) =
      ((∫ σ, X σ * Real.exp (H σ) ∂prior I N : ℝ) : ℂ) -
        Complex.I * ((∫ σ, Y σ * Real.exp (H σ) ∂prior I N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul,
      ← integral_sub (hci X hX) ((hci Y hY).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [signal_null haj,hw]
    push_cast
    ring
  have h2 : (∫ σ, signal a (null a j v) σ * (signal a (null a j v) σ * weight a x U σ)
      ∂prior I N) = ((∫ σ, (X σ^2 - Y σ^2) * Real.exp (H σ) ∂prior I N : ℝ) : ℂ) -
        Complex.I * ((∫ σ, 2 * X σ * Y σ * Real.exp (H σ) ∂prior I N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul,
      ← integral_sub (hci (fun σ => X σ^2 - Y σ^2) ((hX.pow 2).sub (hY.pow 2)))
        ((hci (fun σ => 2 * X σ * Y σ) ((continuous_const.mul hX).mul hY)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [signal_null haj,hw]
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat]
    linear_combination (Y σ : ℂ)^2 * (Real.exp (H σ) : ℂ) * Complex.I_sq
  have h0 : (∫ σ, weight a x U σ ∂prior I N) = (partition H : ℂ) := by
    simp only [hw,integral_complex_ofReal]
    rfl
  rw [h1,h2,h0] at hc
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.mul_im] at hc
  have hp : 0 < partition H := LeeYang.partition_pos hH
  rw [mean,mean,div_pow,div_le_div_iff₀ hp (pow_pos hp 2)]
  have hle : (∫ σ, (X σ^2 - Y σ^2) * Real.exp (H σ) ∂prior I N) * partition H ≤
      (∫ σ, X σ * Real.exp (H σ) ∂prior I N)^2 := by
    nlinarith only [hc,sq_nonneg (∫ σ, Y σ * Real.exp (H σ) ∂prior I N)]
  calc
    _ = ((∫ σ, (X σ^2 - Y σ^2) * Real.exp (H σ) ∂prior I N) * partition H) * partition H := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hp.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
