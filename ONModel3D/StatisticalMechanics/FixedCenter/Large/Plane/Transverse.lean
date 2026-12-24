module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Relative
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorAssociation
import Mathlib.Tactic.Ring

/-! The conditional transverse pair is dominated by the matrix of equal
charges, uniform-phase-diagram/arm/rotation.md, (4), third item. The three
readings used in the variance estimate then follow by division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

theorem sine_bracket_nonpos (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    bracket a b u v J h σ (fun x => XY.im (x i * x i) * XY.im (x j / x i)) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (sine_integral_nonpos u v (coupling_nonneg u v hJ hh σ) i j) (XY.partition_pos _ _ _).le

/-- The third inequality of (4). -/
theorem split_pair_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    2 * split a b u v J h σ i i * pair a b u v J h σ i j ≤ split a b u v J h σ i j := by
  let B := bracket a b u v J h σ
  let F := B (fun x => XY.re (x i * x i))
  let S := B (fun x => XY.re (x i * x j))
  let K := B (fun x => XY.im (x i) * XY.im (x j))
  let ri := radius a b (σ i)
  let rj := radius a b (σ j)
  have hdiv : Continuous (fun x : I → Circle => XY.re (x j / x i)) :=
    XY.continuous_re.comp ((continuous_apply j).div' (continuous_apply i))
  have hsin : Continuous (fun x : I → Circle => XY.im (x i * x i) * XY.im (x j / x i)) :=
    (XY.continuous_im.comp ((continuous_apply i).mul (continuous_apply i))).mul
      (XY.continuous_im.comp ((continuous_apply j).div' (continuous_apply i)))
  have him : Continuous (fun x : I → Circle => XY.im (x i) * XY.im (x j)) :=
    (continuous_im i).mul (continuous_im j)
  have hD : B (fun x => XY.re (x j / x i)) = S + 2 * K := by
    have he : (fun x : I → Circle => XY.re (x j / x i)) =
        fun x => XY.re (x i * x j) + 2 * (XY.im (x i) * XY.im (x j)) := by
      funext x
      rw [XY.real_div, XY.real_mul]
      ring
    simp only [he]
    exact (bracket_add (continuous_re_mul i j) (continuous_const.mul him)).trans
      (congrArg _ (bracket_const_mul _ _))
  have hg : F * (S + 2 * K) ≤ S := by
    have ha := QuantumFieldTheory.SpinField.OrderedPhase.Radial.rotor_association (charge u v)
      (coupling_nonneg (a := a) (b := b) u v hJ hh σ)
      (XY.evaluation i * XY.evaluation i) (XY.evaluation j / XY.evaluation i)
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at ha
    change F * B (fun x => XY.re (x j / x i)) ≤
      B (fun x => XY.re (x i * x i) * XY.re (x j / x i)) at ha
    have he : (fun x : I → Circle => XY.re (x i * x i) * XY.re (x j / x i)) =
        fun x => XY.re (x i * x j) + XY.im (x i * x i) * XY.im (x j / x i) := by
      funext x
      have hx : x i * x j = x i * x i * (x j / x i) := by
        rw [mul_assoc, mul_div_cancel]
      rw [hx, XY.real_mul (x i * x i)]
      ring
    rw [hD, he] at ha
    refine ha.trans ?_
    rw [show B (fun x => XY.re (x i * x j) + XY.im (x i * x i) * XY.im (x j / x i)) =
      S + B (fun x => XY.im (x i * x i) * XY.im (x j / x i)) from
        bracket_add (continuous_re_mul i j) hsin]
    exact add_le_of_nonpos_right (sine_bracket_nonpos hJ hh σ i j)
  have hF : 0 ≤ F := (XY.fourier_nonneg _ (coupling_nonneg u v hJ hh σ)
    (XY.evaluation i * XY.evaluation i)).trans_eq (bracket_character _ σ).symm
  have hS : 0 ≤ S := (XY.fourier_nonneg _ (coupling_nonneg u v hJ hh σ)
    (XY.evaluation i * XY.evaluation j)).trans_eq (bracket_character _ σ).symm
  have hs : 2 * (F * K) ≤ S := by nlinarith only [hg, mul_nonneg hF hS]
  have hri : 0 ≤ ri := radius_nonneg _
  have hrj : 0 ≤ rj := radius_nonneg _
  have hr1 : ri * ri ≤ 1 := (sq ri).symm.trans_le (pow_le_one₀ hri (radius_le_one _))
  change 2 * (ri * ri * F) * (ri * rj * K) ≤ ri * rj * S
  calc
    _ = ri * rj * ((ri * ri) * (2 * (F * K))) := by ring
    _ ≤ ri * rj * ((ri * ri) * S) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hS hr1) (mul_nonneg hri hrj)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
