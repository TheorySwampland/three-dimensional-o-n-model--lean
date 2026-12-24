module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Condition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward

/-! A positive field makes the gradient form coercive in the hidden radius,
center-kernel/projection.md, (5). The lower bound may depend on the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (bracket magnet pair split)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B : Poly I N}

theorem moment_two : moment 0 2 = 1 / 2 := by
  have hr := integral_mul_left_eq_self (μ := XY.uniform) (fun z => XY.im z ^ 2)
    (Circle.exp (Real.pi / 2))
  have he (z : Circle) : XY.im (Circle.exp (Real.pi / 2) * z) = XY.re z := by
    rw [Plane.im_exp_mul, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]
  simp only [he] at hr
  have hs (z : Circle) : XY.re z ^ 2 + XY.im z ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    simpa [XY.re, XY.im, sq] using this
  have hi (f : Circle → ℝ) (hf : Continuous f) : Integrable f XY.uniform :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha := integral_add (hi _ (XY.continuous_re.pow 2)) (hi _ (XY.continuous_im.pow 2))
  simp only [Pi.pow_apply] at ha
  have h1 : ∫ z, (XY.re z ^ 2 + XY.im z ^ 2) ∂XY.uniform = 1 := by
    simp only [hs, integral_const, probReal_univ, one_smul]
  have hm : moment 0 2 = ∫ z, XY.im z ^ 2 ∂XY.uniform := by simp only [moment, pow_zero, one_mul]
  rw [hm]
  linarith only [ha, h1, hr]

/-- A bound for the exponent of the circle system. -/
def bound (J : E → ℝ) (h : I → ℝ) : ℝ := ∑ e, |J e| + ∑ i, |h i|

theorem abs_exponent_le (σ : I → Spin N) (x : I → Circle) :
    |∑ k, Plane.coupling a b u v J h σ k * XY.re (Plane.charge u v k x * 1)| ≤ bound J h := by
  have hre (z : Circle) : |XY.re z| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
  have hr (i : I) : |Plane.radius a b (σ i)| ≤ 1 := by
    rw [abs_of_nonneg (Plane.radius_nonneg _)]
    exact Plane.radius_le_one _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_sum_type, bound]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [abs_mul, Plane.coupling, Sum.elim_inl, abs_mul, abs_mul]
    refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (abs_nonneg _))) (hre _) |>.trans (mul_le_of_le_one_right (abs_nonneg _) ?_)
    exact mul_le_of_le_one_left (abs_nonneg _) (hr _) |>.trans (hr _)
  · rw [abs_mul, Plane.coupling, Sum.elim_inr, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hre _) |>.trans
      (mul_le_of_le_one_right (abs_nonneg _) (hr _))

/-- The conditional second moment of the transverse coordinate. -/
theorem pair_self_ge (σ : I → Spin N) (i : I) :
    Real.exp (-(2 * bound J h)) / 2 * Plane.radius a b (σ i) ^ 2 ≤ pair a b u v J h σ i i := by
  let W := XY.angleWeight (Plane.charge u v) (Plane.coupling a b u v J h σ) 1
  let K := bound J h
  have hW : Continuous W := XY.continuous_angleWeight _ _ _
  have hl (x : I → Circle) : Real.exp (-K) ≤ W x :=
    Real.exp_le_exp.mpr (abs_le.mp (abs_exponent_le σ x)).1
  have hu (x : I → Circle) : W x ≤ Real.exp K :=
    Real.exp_le_exp.mpr (abs_le.mp (abs_exponent_le σ x)).2
  have hm : ∫ x, XY.im (x i) ^ 2 ∂XY.product I = 1 / 2 := by
    rw [← moment_two]
    simp only [moment, pow_zero, one_mul]
    exact integral_comp_eval (μ := fun _ : I => XY.uniform) (i := i)
      (f := fun z => XY.im z ^ 2) (XY.continuous_im.pow 2).aestronglyMeasurable
  have hi {F : (I → Circle) → ℝ} (hF : Continuous F) : Integrable F (XY.product I) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : Continuous fun x : I → Circle => XY.im (x i) ^ 2 := (Plane.continuous_im i).pow 2
  have hn : Real.exp (-K) * (1 / 2) ≤ ∫ x, XY.im (x i) * XY.im (x i) * W x ∂XY.product I := by
    rw [← hm, ← integral_const_mul]
    refine integral_mono ((hi hs).const_mul _) (hi (((Plane.continuous_im i).mul
      (Plane.continuous_im i)).mul hW)) fun x => ?_
    dsimp only
    rw [← sq, mul_comm]
    exact mul_le_mul_of_nonneg_left (hl x) (sq_nonneg _)
  have hz : XY.partition (Plane.charge u v) (Plane.coupling a b u v J h σ) 1 ≤ Real.exp K := by
    refine (integral_mono (hi hW) (integrable_const (Real.exp K)) hu).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hp := XY.partition_pos (Plane.charge u v) (Plane.coupling a b u v J h σ) 1
  have hb : Real.exp (-(2 * K)) / 2 ≤ bracket a b u v J h σ (fun x => XY.im (x i) * XY.im (x i)) := by
    rw [bracket, XY.angleAverage, le_div_iff₀ hp]
    refine le_trans ?_ hn
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
    rw [show -(2 * K) = -K + -K by ring, Real.exp_add, Real.exp_neg]
    field_simp
  rw [pair, ← sq, mul_comm]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem magnet_ge (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i : I) :
    h i * (Real.exp (-(2 * bound J h)) / 2 * Plane.radius a b (σ i) ^ 2) ≤
      magnet a b u v J h σ i := by
  rw [← Plane.sum_pair]
  refine (mul_le_mul_of_nonneg_left (pair_self_ge (u := u) (v := v) σ i) (hh i)).trans ?_
  exact Finset.single_le_sum (f := fun j => h j * pair a b u v J h σ i j)
    (fun j _ => mul_nonneg (hh j) (Plane.pair_nonneg hJ hh σ i j)) (Finset.mem_univ i)

/-- A field with a positive lower bound gives coercivity. -/
theorem coercive_act (hab : a ≠ b) (hB : B ∈ visible I a b) (hJ : ∀ e, 0 ≤ J e) {c : ℝ}
    (hc : 0 < c) (hh : ∀ i, c ≤ h i) : Coercive a b (act a u v J h B) := by
  classical
  let S := act a u v J h B
  let K := Real.exp (-(2 * bound J h)) / 2
  have hh0 (i : I) : 0 ≤ h i := hc.le.trans (hh i)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ σ, Real.exp (-M) ≤ Real.exp (ev S σ) :=
    ⟨‖evC S‖, fun σ => Real.exp_le_exp.mpr (abs_le.mp ((evC S).norm_coe_le_norm σ)).1⟩
  refine ⟨c * K * Real.exp (-M), by positivity, fun φ hφ => ?_⟩
  rw [radialForm, form, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hv : pderiv (i, k) φ * pderiv (i, k) φ ∈ visible I a b :=
    mul_mem (visible_pderiv hφ _) (visible_pderiv hφ _)
  have hi := integral_condition hab S (G := evC (pderiv (i, k) φ * pderiv (i, k) φ))
    (visible_ev hab hv) (evC (X (i, a)))
  have he : ∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) φ)) σ * Real.exp (ev S σ)
      ∂prior I N = ∫ σ, ev (pderiv (i, k) φ * pderiv (i, k) φ) σ * magnet a b u v J h σ i *
        Real.exp (ev S σ) ∂prior I N := by
    refine Eq.trans ?_ (hi.symm.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [ev_mul, evC_apply]
      ring
    · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [condition_first hab hB]
      rfl
  have hint : Integrable (fun σ => ev (pderiv (i, k) φ * pderiv (i, k) φ) σ *
      magnet a b u v J h σ i * Real.exp (ev S σ)) (prior I N) := by
    have := integrable_weight S ((evC (pderiv (i, k) φ * pderiv (i, k) φ)) *
      condition hab S (evC (X (i, a)))).continuous
    refine this.congr (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [ContinuousMap.mul_apply, condition_first hab hB]
    rfl
  rw [he, ← integral_const_mul]
  refine integral_mono ?_ hint fun σ => ?_
  · refine ((integrable_ev ((X (i, a) ^ 2 + X (i, b) ^ 2) * pderiv (i, k) φ ^ 2)).congr
      (Filter.Eventually.of_forall fun σ => ?_)).const_mul _
    simp
  · have hm := magnet_ge (a := a) (b := b) (u := u) (v := v) hJ hh0 σ i
    rw [Plane.radius_sq hab] at hm
    have h1 : c * (K * ((σ i).val a ^ 2 + (σ i).val b ^ 2)) ≤ magnet a b u v J h σ i :=
      (mul_le_mul_of_nonneg_right (hh i) (by positivity)).trans hm
    dsimp only
    rw [ev_mul, ← sq]
    have h2 := mul_le_mul h1 (hM σ) (Real.exp_pos _).le
      (Plane.magnet_nonneg hJ hh0 σ i)
    calc c * K * Real.exp (-M) * (((σ i).val a ^ 2 + (σ i).val b ^ 2) * ev (pderiv (i, k) φ) σ ^ 2)
        = ev (pderiv (i, k) φ) σ ^ 2 * (c * (K * ((σ i).val a ^ 2 + (σ i).val b ^ 2)) *
            Real.exp (-M)) := by ring
      _ ≤ ev (pderiv (i, k) φ) σ ^ 2 * (magnet a b u v J h σ i * Real.exp (ev S σ)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
