module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Gauge
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Phase
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Modulus
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading

/-! The partition function with turned legs is even in the angle. Its modulus
grows at most like the exponential of the contact cost of an arbitrary
distribution of the imaginary angle over the edges and the legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open FixedCenter.Large (contact wedge)
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal (axisFlip axisFlip_self axisFlip_other)
open scoped InnerProductSpace

variable {I E K : Type} [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g d : K → ℝ}


/-- The contact cost of the imaginary angle `y` distributed by `φ`. -/
def gaugeCost (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (φ : I → ℝ) (y : ℝ) : ℝ :=
  ∑ e, J e * (Real.cosh (y * (φ (v e) - φ (u e))) - 1) +
    ∑ k, g k * (Real.cosh (y * (d k - φ (κ k))) - 1)

theorem gaugeCost_nonneg (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k) (φ : I → ℝ) (y : ℝ) :
    0 ≤ gaugeCost u v J κ g d φ y :=
  add_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (hJ e) (sub_nonneg.mpr (Real.one_le_cosh _)))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hg k) (sub_nonneg.mpr (Real.one_le_cosh _)))

theorem abs_turned_le (hij : i ≠ j) (α : ℝ) (s : Spin N) :
    |Real.cos α * s.val i - Real.sin α * s.val j| ≤ 1 := by
  have h1 : s.val i * s.val i + s.val j * s.val j ≤ 1 :=
    (le_abs_self _).trans (FixedCenter.Large.Angle.abs_contact_le hij s s)
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  nlinarith only [h1, Real.sin_sq_add_cos_sq α,
    sq_nonneg (Real.sin α * s.val i + Real.cos α * s.val j),
    mul_self_nonneg (s.val i), mul_self_nonneg (s.val j)]

theorem re_gaugeAction_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k) (φ : I → ℝ)
    (θ y : ℝ) (σ : I → Spin N) :
    (gaugeAction i j u v J κ g d φ θ (y * Complex.I) σ).re ≤ exchange u v J σ +
      ∑ k, g k * (Real.cos (θ * d k) * (σ (κ k)).val i - Real.sin (θ * d k) * (σ (κ k)).val j) +
        gaugeCost u v J κ g d φ y := by
  have he (a : ℝ) (c w : ℝ) : ((Complex.cos (y * Complex.I * (a:ℂ)) - 1) * (c : ℂ) +
      Complex.sin (y * Complex.I * (a:ℂ)) * (w : ℂ)).re = (Real.cosh (y * a) - 1) * c := by
    rw [show (y:ℂ) * Complex.I * (a:ℂ) = ((y * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    ring
  have hk (a b X Y : ℝ) : (Complex.cos (a + y * Complex.I * (b:ℂ)) * (X:ℂ) -
      Complex.sin (a + y * Complex.I * (b:ℂ)) * (Y:ℂ)).re =
        Real.cosh (y * b) * (Real.cos a * X - Real.sin a * Y) := by
    rw [show (y:ℂ) * Complex.I * (b:ℂ) = ((y * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_add_mul_I, Complex.sin_add_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [gaugeAction, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.re_sum]
  have h1 : ∑ e, ((J e : ℂ) * ((Complex.cos (y * Complex.I * (φ (v e) - φ (u e) : ℝ)) - 1) *
      (contact i j (σ (u e)) (σ (v e)) : ℂ) + Complex.sin (y * Complex.I * (φ (v e) - φ (u e) : ℝ)) *
        (wedge i j (σ (u e)) (σ (v e)) : ℂ))).re ≤
          ∑ e, J e * (Real.cosh (y * (φ (v e) - φ (u e))) - 1) := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Complex.re_ofReal_mul, he]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_cosh _))
      ((le_abs_self _).trans (FixedCenter.Large.Angle.abs_contact_le hij _ _))) (hJ e)
  have h2 : ∑ k, ((g k : ℂ) * (Complex.cos ((θ:ℂ) * d k + y * Complex.I * (d k - φ (κ k) : ℝ)) *
      ((σ (κ k)).val i : ℂ) - Complex.sin ((θ:ℂ) * d k + y * Complex.I * (d k - φ (κ k) : ℝ)) *
        ((σ (κ k)).val j : ℂ))).re ≤
          ∑ k, g k * (Real.cos (θ * d k) * (σ (κ k)).val i - Real.sin (θ * d k) * (σ (κ k)).val j) +
            ∑ k, g k * (Real.cosh (y * (d k - φ (κ k))) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul θ, hk, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hg k)
    have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_turned_le hij (θ * d k) (σ (κ k))))
      (sub_nonneg.mpr (Real.one_le_cosh (y * (d k - φ (κ k)))))
    linarith only [h3]
  rw [gaugeCost]
  linarith only [h1, h2]

variable [Fintype I]

/-- The growth in the imaginary direction. -/
theorem norm_legValue_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k) (φ : I → ℝ)
    (θ y : ℝ) : ‖legValue (N := N) i j u v J κ g d (θ + y * Complex.I)‖ ≤
      Real.exp (gaugeCost u v J κ g d φ y) * ‖legValue (N := N) i j u v J κ g d 0‖ := by
  classical
  have h0 : ‖legValue (N := N) i j u v J κ g d 0‖ =
      ∫ σ, phaseWeight i j u v J κ g 0 σ ∂prior I N := by
    have h1 : legValue (N := N) i j u v J κ g d 0 =
        ((∫ σ, phaseWeight i j u v J κ g 0 σ ∂prior I N : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp [legAction, phaseWeight]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact integral_nonneg fun σ => Real.exp_nonneg _
  rw [legValue_gauge hij φ, h0]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (integral_phase_le (u := u) (v := v) (κ := κ) hij hJ hg fun k => θ * d k) (Real.exp_nonneg _))
  rw [← integral_const_mul]
  have hc : Continuous fun σ : I → Spin N =>
      Complex.exp (gaugeAction i j u v J κ g d φ θ (y * Complex.I) σ) := by
    simp only [← gaugeMap_apply]
    exact (gaugeMap i j u v J κ g d φ θ (y * Complex.I)).continuous.cexp
  refine integral_mono (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_phaseWeight _).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun σ => ?_
  dsimp only
  rw [Complex.norm_exp, phaseWeight, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ((re_gaugeAction_le hij hJ hg φ θ y σ).trans_eq ?_)
  ring

/-- Reversing the second axis of the plane reverses the angle. -/
theorem legValue_neg (hij : i ≠ j) (z : ℂ) :
    legValue (N := N) i j u v J κ g d (-z) = legValue i j u v J κ g d z := by
  let F : (I → Spin N) ≃ₜ (I → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin (axisFlip j)
  have hF : MeasurePreserving F (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin (axisFlip j)) fun _ => rotateSpin_measurePreserving _
  refine (hF.integral_comp F.measurableEmbedding _).symm.trans
    (integral_congr_ae (ae_of_all _ fun σ => congrArg Complex.exp ?_))
  have h1 (x : I) : (F σ x).val i = (σ x).val i := axisFlip_other hij _
  have h2 (x : I) : (F σ x).val j = -(σ x).val j := axisFlip_self j _
  have h3 : exchange u v J (F σ) = exchange u v J σ :=
    Finset.sum_congr rfl fun e _ => congrArg _ ((axisFlip j).inner_map_map _ _)
  simp only [legAction, h1, h2, h3, neg_mul, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg,
    mul_neg, neg_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
