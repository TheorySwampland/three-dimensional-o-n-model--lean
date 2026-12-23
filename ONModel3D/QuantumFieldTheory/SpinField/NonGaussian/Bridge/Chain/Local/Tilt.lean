module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Cone

/-! A direction in a narrow cone is carried to the axis by an orthogonal matrix close to the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric Matrix
open Harmonic.Magnetic (length length_pos length_sq)
open Harmonic.Pair (axisPoint)
open scoped Topology

variable {u y : Point 2} {κ ε : ℝ}

/-- The reflection in the plane orthogonal to u. -/
def flip (u : Point 2) : Matrix (Fin 3) (Fin 3) ℝ := 1-(2/(u ⬝ᵥ u)) • vecMulVec u u

theorem flip_transpose (u : Point 2) : (flip u).transpose = flip u := by
  rw [flip,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec]

theorem flip_square (hu : u ⬝ᵥ u ≠ 0) : flip u*flip u = 1 := by
  have h : vecMulVec u u*vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec,vecMulVec_smul]
  rw [flip,sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,smul_mul_smul_comm,h,smul_smul]
  have e : 2/(u ⬝ᵥ u)*(2/(u ⬝ᵥ u))*(u ⬝ᵥ u) = 2/(u ⬝ᵥ u)+2/(u ⬝ᵥ u) := by field_simp; norm_num
  rw [e,add_smul]
  abel

theorem flip_mulVec (u x : Point 2) : (flip u).mulVec x = x-(2/(u ⬝ᵥ u)*(u ⬝ᵥ x)) • u := by
  rw [flip,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  ring

/-- The rotation which carries the direction z to the first axis. -/
def tilt (z : Point 2) : Matrix (Fin 3) (Fin 3) ℝ := flip (z+axisPoint 1)*flip z

theorem axis_square : axisPoint 1 ⬝ᵥ axisPoint 1 = 1 := by simp [axisPoint]

theorem tilt_one : tilt (axisPoint 1) = 1 := by
  have h : flip (axisPoint 1+axisPoint 1) = flip (axisPoint 1) := by
    rw [flip,flip,← two_smul ℝ (axisPoint 1),smul_dotProduct,dotProduct_smul,axis_square,smul_vecMulVec,vecMulVec_smul,
      smul_smul,smul_smul]
    norm_num
  rw [tilt,h,flip_square (by rw [axis_square]; exact one_ne_zero)]

theorem tilt_continuous : ContinuousAt tilt (axisPoint 1) := by
  have hc (f : Point 2 → Point 2) (hf : Continuous f) (h : f (axisPoint 1) ⬝ᵥ f (axisPoint 1) ≠ 0) :
      ContinuousAt (fun z => flip (f z)) (axisPoint 1) := by
    refine continuousAt_const.sub (ContinuousAt.smul (continuousAt_const.div
      (hf.dotProduct hf).continuousAt h) (Continuous.continuousAt ?_))
    exact Continuous.matrix_vecMulVec hf hf
  refine (hc _ (continuous_id.add continuous_const) ?_).mul (hc _ continuous_id ?_)
  · simp [axisPoint]
  · rw [axis_square]; exact one_ne_zero

theorem tilt_orthogonal {z : Point 2} (hz : z ⬝ᵥ z = 1) (h : 0 < z 0) : (tilt z).transpose*tilt z = 1 := by
  have h₁ : (z+axisPoint 1) ⬝ᵥ (z+axisPoint 1) ≠ 0 := by
    have : (z+axisPoint 1) ⬝ᵥ (z+axisPoint 1) = z ⬝ᵥ z+2*z 0+1 := by
      simp [dotProduct,Fin.sum_univ_three,axisPoint]; ring
    rw [this,hz]; positivity
  rw [tilt,transpose_mul,flip_transpose,flip_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (flip (z+axisPoint 1)),
    flip_square h₁,Matrix.one_mul,flip_square (by rw [hz]; exact one_ne_zero)]

theorem tilt_axis {z : Point 2} (hz : z ⬝ᵥ z = 1) (h : 0 < z 0) : (tilt z).mulVec z = axisPoint 1 := by
  have h₀ : axisPoint 1 ⬝ᵥ z = z 0 := by simp [axisPoint]
  have h₀' : z ⬝ᵥ axisPoint 1 = z 0 := by simp [axisPoint]
  have h₁ : (z+axisPoint 1) ⬝ᵥ (z+axisPoint 1) = 2*(1+z 0) := by
    rw [add_dotProduct,dotProduct_add,dotProduct_add,hz,axis_square,h₀,h₀']; ring
  rw [tilt,← mulVec_mulVec,flip_mulVec z,hz,flip_mulVec,h₁]
  have h₂ : z-(2/1*1:ℝ) • z = -z := by module
  rw [h₂,dotProduct_neg,add_dotProduct,hz,h₀]
  have h₃ : 2/(2*(1+z 0))*(-(1+z 0)) = -1 := by field_simp
  rw [h₃]
  module

/-- Directions in a narrow cone are close to the axis up to a small rotation. -/
theorem slim_tilt (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ y ∈ slim κ, y ≠ 0 →
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ Q.transpose*Q = 1 ∧
      Q.mulVec y = axisPoint (σ*length y) ∧ ∀ x : Point 2, ‖Q.transpose.mulVec x-x‖ ≤ ε*‖x‖ := by
  have hentry : ∀ᶠ z in 𝓝 (axisPoint 1), ∀ i j, |tilt z i j-(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε/3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : ContinuousAt (fun z => tilt z i j) (axisPoint 1) :=
      (continuous_apply_apply i j).continuousAt.comp tilt_continuous
    have := Metric.tendsto_nhds.mp h (ε/3) (by positivity)
    simpa only [Real.dist_eq,tilt_one] using this
  obtain ⟨ρ,hρ,hh⟩ := Metric.eventually_nhds_iff.mp hentry
  let κ := min (1/2) (ρ/4)
  have hκ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1/2 := min_le_left ..
  have hκ₂ : κ ≤ ρ/4 := min_le_right ..
  have key (y : Point 2) (hy : y ∈ slim κ) (h₀ : 0 < y 0) : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose*Q = 1 ∧
      Q.mulVec y = axisPoint (length y) ∧ ∀ x : Point 2, ‖Q.transpose.mulVec x-x‖ ≤ ε*‖x‖ := by
    have hyn : y ≠ 0 := fun h => by rw [h] at h₀; exact lt_irrefl _ h₀
    have hL := length_pos hyn
    let z := (length y)⁻¹ • y
    have hz : z ⬝ᵥ z = 1 := by
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      have : y ⬝ᵥ y = length y^2 := by rw [length_sq,dotProduct]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [this]
      field_simp
    have hz₀ : 0 < z 0 := mul_pos (inv_pos.mpr hL) h₀
    have hs : z 0^2+z 1^2+z 2^2 = 1 := by
      rw [← hz,dotProduct,Fin.sum_univ_three]; ring
    have hz₁ : z 0 ≤ 1 := by nlinarith only [hs,sq_nonneg (z 1),sq_nonneg (z 2),hz₀]
    have hc (i : Fin 3) (hi : |y i| < κ*|y 0|) : |z i| ≤ κ := by
      have h₁ : |z i| = (length y)⁻¹*|y i| := by
        change |(length y)⁻¹*y i| = _
        rw [abs_mul,abs_of_pos (inv_pos.mpr hL)]
      have h₂ : z 0 = (length y)⁻¹*|y 0| := by rw [abs_of_pos h₀]; rfl
      rw [h₁]
      have := mul_le_mul_of_nonneg_left hi.le (inv_pos.mpr hL).le
      have h₃ := mul_le_mul_of_nonneg_left hz₁ hκ.le
      rw [h₂] at h₃
      linarith only [this,h₃]
    have k₁ := hc 1 hy.1
    have k₂ := hc 2 hy.2
    have k₃ : |z 0-1| ≤ 2*κ := by
      rw [abs_of_nonpos (by linarith only [hz₁])]
      have a₁ := sq_le_sq' (by linarith only [neg_abs_le (z 1),k₁]) ((le_abs_self _).trans k₁)
      have a₂ := sq_le_sq' (by linarith only [neg_abs_le (z 2),k₂]) ((le_abs_self _).trans k₂)
      nlinarith only [hs,a₁,a₂,hz₀,hz₁,hκ,hκ₁]
    have hd : dist z (axisPoint 1) < ρ := by
      rw [dist_eq_norm]
      refine ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_).trans_lt
        (show 2*κ < ρ by linarith only [hκ₂,hρ])
      rw [Real.norm_eq_abs,Pi.sub_apply]
      fin_cases i
      · simpa [axisPoint] using k₃
      · simpa [axisPoint] using k₁.trans (by linarith only [hκ] : κ ≤ 2*κ)
      · simpa [axisPoint] using k₂.trans (by linarith only [hκ] : κ ≤ 2*κ)
    refine ⟨tilt z,tilt_orthogonal hz hz₀,?_,fun x => ?_⟩
    · have : y = length y • z := by rw [smul_smul,mul_inv_cancel₀ hL.ne',one_smul]
      rw [this,mulVec_smul,tilt_axis hz hz₀,← this]
      ext i
      fin_cases i <;> simp [axisPoint]
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have e : ((tilt z).transpose.mulVec x-x) i = ∑ j, (tilt z j i-(1 : Matrix (Fin 3) (Fin 3) ℝ) j i)*x j := by
        have e₁ : x = (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose.mulVec x := by
          rw [transpose_one,one_mulVec]
        rw [Pi.sub_apply]
        have e₂ : x i = ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose i j*x j := congrFun e₁ i
        have e₃ : (tilt z).transpose.mulVec x i = ∑ j, (tilt z).transpose i j*x j := rfl
        rw [e₂,e₃,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [transpose_apply,transpose_apply,sub_mul]
      rw [e,Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
        (show ∑ _j : Fin 3, ε/3*‖x‖ = ε*‖x‖ by simp; ring))
      rw [abs_mul]
      exact mul_le_mul (hh hd j i).le (norm_le_pi_norm x j) (abs_nonneg _) (by positivity)
  refine ⟨κ,hκ,by linarith only [hκ₁],fun y hy hn => ?_⟩
  have h₀ : y 0 ≠ 0 := fun h => by
    have := hy.1
    rw [h,abs_zero,mul_zero] at this
    linarith only [this,abs_nonneg (y 1)]
  rcases lt_or_gt_of_ne h₀ with h | h
  · obtain ⟨Q,h₁,h₂,h₃⟩ := key (-y) (by simpa [slim] using hy) (by rw [Pi.neg_apply]; linarith only [h])
    refine ⟨Q,-1,.inr rfl,h₁,?_,h₃⟩
    have hl : length (-y) = length y := by
      rw [length,length,WithLp.toLp_neg,norm_neg]
    rw [mulVec_neg,hl] at h₂
    rw [← neg_neg (Q.mulVec y),h₂]
    ext i
    fin_cases i <;> simp [axisPoint]
  · obtain ⟨Q,h₁,h₂,h₃⟩ := key y hy h
    exact ⟨Q,1,.inl rfl,h₁,by rw [one_mul]; exact h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
