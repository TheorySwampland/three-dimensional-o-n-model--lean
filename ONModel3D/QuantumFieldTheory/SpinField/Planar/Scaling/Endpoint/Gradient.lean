module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Displacement

/-! If the three-halves amplitude is bounded, the mirror estimate
of sector/fold.md can be summed without a logarithmic loss. For points
deep inside the cube use the decay on the reflected leg. Near each face
the reflected displacement estimate supplies the distance to that face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open MeasureTheory NonGaussian Bridge.Prediction Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open StatisticalMechanics.Directional (adjacent card_adjacent)
open StatisticalMechanics.PhaseDiagram (abs_spinTwoPoint_le_one)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {x y : Site} {A B : ℝ}

def power (r : ℕ) : ℝ := (r : ℝ) * √(r : ℝ)

theorem power_pos {r : ℕ} (hr : 0 < r) : 0 < power r := by
  have : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold power
  positivity

theorem power_eq {r : ℕ} (hr : 0 < r) : power r = (r : ℝ) ^ (3 / 2 : ℝ) := by
  have h : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add h,Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  rfl

theorem axial_decay (hν : IsFreeBoundaryState betaChi ν)
    (hX : ∀ r : ℕ, 0 < r → boxSum ν r ≤ A * power r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, 0 < r → axial ν r ≤ B / power r := by
  refine ⟨max 1 (pointDecayConstant*A),le_max_left _ _,fun r hr => ?_⟩
  have h : power r ^ 2 = (r : ℝ) ^ 3 := by
    rw [power,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  calc
    _ ≤ pointDecayConstant * boxSum ν r / (r : ℝ)^3 := axial_upper hν hr
    _ ≤ pointDecayConstant * (A * power r) / (r : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hX _ hr)
        pointDecayConstant_pos.le) (by positivity)
    _ = (pointDecayConstant * A) / power r := by
      rw [← h,← mul_assoc,sq,mul_div_mul_right _ _ (power_pos hr).ne']
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (power_pos hr).le

private theorem mirror_zero (hν : IsFreeBoundaryState betaChi ν)
    (hg : ∀ r : ℕ, 0 < r → axial ν r ≤ B / power r) (hR : 0 < R) (e : Side) :
    twoPoint ν (mirror R e 0) ≤ B / power R := by
  refine (twoPoint_le_axial hν _ e.1).trans ((axial_antitone hν ?_).trans (hg R hR))
  have h := mirror_coord R e 0
  simp only [sub_zero,level,Pi.zero_apply,zero_add] at h
  rw [h]
  split <;> omega

private theorem mirror_leg (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B)
    (hg : ∀ r : ℕ, 0 < r → axial ν r ≤ B / power r)
    (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    twoPoint ν (mirror R e y - y) ≤ B / power (layer R e x + 1) := by
  by_cases h : layer R e x = 0
  · rw [h]
    simp only [power,zero_add,Nat.cast_one,Real.sqrt_one,mul_one,div_one]
    exact (le_abs_self _).trans ((abs_spinTwoPoint_le_one ν _).trans hB)
  exact (twoPoint_le_axial hν _ e.1).trans ((axial_antitone hν
    (show layer R e x + 1 ≤ _ from le_trans (by omega) (mirror_adjacent e hx hy))).trans
      (hg _ (by omega)))

private theorem far_leg {k : ℕ} (hR : 0 < R) (hk : 0 < k) (hB : 0 ≤ B)
    (h : (R : ℝ) ≤ 80 * (k:ℝ)) :
    B / power k ≤ 6400 * B / power R := by
  have h' : √(R:ℝ) ≤ 80 * √(k:ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 80), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right
      (by norm_num) (Nat.cast_nonneg k)))
  rw [div_le_div_iff₀ (power_pos hk) (power_pos hR)]
  calc
    _ ≤ B * (80 * (k:ℝ) * (80 * √(k:ℝ))) := mul_le_mul_of_nonneg_left
      (mul_le_mul h h' (Real.sqrt_nonneg _) (by positivity)) hB
    _ = _ := by unfold power; ring

private def D : ℝ := 5 * 16 * pointDecayConstant * 32^3

private theorem D_pos : 0 < D := by
  have := pointDecayConstant_pos
  unfold D
  positivity

private theorem edge (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B)
    (hg : ∀ r : ℕ, 0 < r → axial ν r ≤ B / power r)
    (hR : 16 ≤ R) (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y) ≤
      6400 * B / power R * twoPoint ν x +
        (2 * D * B * boxSum ν R / (R:ℝ)^4) * (√((layer R e x : ℝ) + 1))⁻¹ := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h₁ := zero_lt_one.trans_le hB
  have h₂ := twoPoint_nonneg hν x
  have h₃ := twoPoint_nonneg hν (mirror R e y - y)
  have h₄ := boxSum_pos hν R
  have h₅ := D_pos
  have h₆ := power_pos (r := R) (by omega)
  have h := mirror_leg hν hB hg e hx hy
  rcases le_total (R : ℝ) (80 * ((layer R e x : ℝ) + 1)) with hfar|hnear
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_comm _ (twoPoint ν x)]
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add] at hfar
    exact mul_le_mul (sub_le_self _ (twoPoint_nonneg hν _))
      (h.trans (far_leg (by omega) (by omega) h₁.le hfar)) h₃ h₂
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hdist : ‖mirror R e x - x‖ ≤ (R:ℝ) / 40 := by
    rw [mirror_norm e hx]
    linarith only [hnear]
  have hx' : 3 / 4 * (R : ℝ) ≤ ‖x‖ := by linarith only [hnear,layer_lower e hx,hp]
  have hd := Cone.displacement hν hR hx' hdist
  rw [add_sub_cancel,abs_sub_comm,mirror_norm e hx] at hd
  refine (mul_le_mul ((le_abs_self _).trans hd) h h₃ ?_).trans_eq ?_
  · exact (abs_nonneg _).trans hd
  simp only [D,power,Nat.cast_add,Nat.cast_one]
  field_simp

theorem face_bound (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B)
    (hg : ∀ r : ℕ, 0 < r → axial ν r ≤ B / power r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 16 ≤ R → ∀ e : Side,
      twoPoint ν (mirror R e 0) + (∑ x ∈ box R, ∑ y ∈ adjacent x,
        (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y)) ≤
        K * (boxSum ν R / power R) := by
  have hb := zero_lt_one.trans_le hB
  have hd := D_pos
  refine ⟨B + 6 * (6400 * B + 72 * D * B),by positivity,fun R hR e => ?_⟩
  have hr : 0 < R := by omega
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hp := power_pos hr
  have hX := boxSum_pos hν R
  let A := 6400 * B / power R
  let H := 2 * D * B * boxSum ν R / (R:ℝ)^4
  have ha : 0 ≤ A := by unfold A; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  rw [add_mul,mul_assoc 6]
  refine add_le_add ((mirror_zero hν hg hr e).trans ?_) ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hb.le (one_le_boxSum hν _)) hp.le
  calc
    _ ≤ ∑ x ∈ box R, 6 * (A * twoPoint ν x + H * (√((layer R e x : ℝ) + 1))⁻¹) := by
      refine Finset.sum_le_sum fun x hx => ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun y hy => edge hν hB hg hR e hx hy)).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_adjacent x)
      have := twoPoint_nonneg hν x
      change 0 ≤ A * twoPoint ν x + H * _
      positivity
    _ ≤ 6 * (A * boxSum ν R + H * (36 * (R:ℝ)^2 * √(R:ℝ))) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (layer_sum e hr) hh)) (by norm_num)
    _ = _ := by
      unfold A H power
      have hs := Real.sq_sqrt hr'.le
      field_simp
      rw [hs]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
