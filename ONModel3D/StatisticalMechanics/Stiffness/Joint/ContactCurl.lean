module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactEnergy

/-! Square norms of the curl of one component with small support, and of a bounded
component. With a centered coordinate factor each norm gains one power of the
radius, as needed for the commutators with the coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)

theorem dot_single (i : Fin 3) (g : RealTest) :
    dot (Pi.single i g) (Pi.single i g) = ∫ y, g y ^ 2 := by
  rw [dot, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hj]]
  simp [sq]

theorem dot_curl_single_le (i : Fin 3) (f : RealTest) :
    dot (curl (Pi.single i f)) (curl (Pi.single i f)) ≤ gradientEnergy f := by
  have h (j : Fin 3) : 0 ≤ ∫ y, axisDerivative j f y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [gradientEnergy_eq, dot, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> simp [curl, ← sq, show (1:Fin 3) + 1 = 2 from rfl,
    show (1:Fin 3) + 2 = 0 from rfl, show (2:Fin 3) + 1 = 0 from rfl,
    show (2:Fin 3) + 2 = 1 from rfl] <;> linarith only [h0, h1, h2]

variable {f : RealTest} {x : Point 2} {r : ℝ}

theorem centered_zero (a : Fin 3) (z : ℝ) (hf : ∀ y, r < ‖y - x‖ → f y = 0) (y : Point 2)
    (hy : r < ‖y - x‖) : centered a z f y = 0 := by
  rw [centered_apply, hf y hy, mul_zero]

theorem abs_coord_le (a : Fin 3) {y : Point 2} (hy : ¬ r < ‖y - x‖) : |y a - x a| ≤ r :=
  (norm_le_pi_norm (y - x) a).trans (not_lt.mp hy)

theorem norm_centered_le (hr : 0 < r) (a : Fin 3) {L : ℝ} (hb : ∀ y, ‖f y‖ ≤ L)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) (y : Point 2) : ‖centered a (x a) f y‖ ≤ r * L := by
  have hL := (norm_nonneg _).trans (hb y)
  by_cases hy : r < ‖y - x‖
  · rw [centered_zero a _ hf y hy, norm_zero]
    positivity
  · rw [centered_apply, norm_mul]
    exact mul_le_mul (abs_coord_le a hy) (hb y) (norm_nonneg _) hr.le

/-- A centered coordinate gains the square of the radius in the Dirichlet energy. -/
theorem gradientEnergy_centered_le (a : Fin 3) (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    gradientEnergy (centered a (x a) f) ≤ 10 * r^2 * gradientEnergy f := by
  have hd (i : Fin 3) (y) (hy : r < ‖y - x‖) : axisDerivative i f y = 0 := by
    by_contra h
    have hs : tsupport (⇑f) ⊆ Metric.closedBall x r := by
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hn
      exact hz (hf z (not_le.mp hn))
    have h1 := Metric.mem_closedBall.mp
      (hs (tsupport_axisDerivative_subset i f (subset_tsupport _ h)))
    rw [dist_eq_norm] at h1
    exact h1.not_gt hy
  have h1 (i : Fin 3) : (∫ y, axisDerivative i (centered a (x a) f) y ^ 2) ≤
      (if i = a then 2 * ∫ y, f y ^ 2 else 0) + 2 * r^2 * ∫ y, axisDerivative i f y ^ 2 := by
    have h2 (y : Point 2) : axisDerivative i (centered a (x a) f) y ^ 2 ≤
        (if i = a then 2 * f y ^ 2 else 0) + 2 * r^2 * axisDerivative i f y ^ 2 := by
      have h3 : (centered a (x a) (axisDerivative i f) y)^2 ≤ r^2 * axisDerivative i f y ^ 2 := by
        by_cases hy : r < ‖y - x‖
        · rw [centered_zero a _ (hd i) y hy, hd i y hy]
          simp
        · rw [centered_apply, mul_pow]
          have h := abs_le.mp (abs_coord_le a hy)
          exact mul_le_mul_of_nonneg_right (sq_le_sq' h.1 h.2) (sq_nonneg _)
      rw [axisDerivative_centered, add_apply]
      split_ifs with hi
      · nlinarith only [h3, sq_nonneg (f y - centered a (x a) (axisDerivative i f) y)]
      · rw [zero_apply, zero_add, zero_add]
        nlinarith only [h3, sq_nonneg (centered a (x a) (axisDerivative i f) y)]
    have hi : Integrable fun y => if i = a then 2 * f y ^ 2 else 0 := by
      split_ifs
      · exact (integrable_sq f).const_mul 2
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_sq _)
      (hi.add ((integrable_sq (axisDerivative i f)).const_mul _)) h2).trans_eq ?_
    rw [integral_add' hi ((integrable_sq _).const_mul _), integral_const_mul]
    congr 1
    split_ifs
    · rw [integral_const_mul]
    · exact integral_zero _ _
  rw [gradientEnergy_eq]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← gradientEnergy_eq, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ a)]
  linarith only [integral_sq_le_energy hf]

theorem dot_curl_le (hr : 0 < r) (i : Fin 3) {M : ℝ} (hM : ∀ y, ‖negativeLaplace f y‖ ≤ M)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    dot (curl (Pi.single i f)) (curl (Pi.single i f)) ≤ 32 * r^5 * M^2 :=
  (dot_curl_single_le i f).trans (gradientEnergy_le hr hM hf)

theorem dot_curl_centered_le (hr : 0 < r) (i a : Fin 3) {M : ℝ}
    (hM : ∀ y, ‖negativeLaplace f y‖ ≤ M) (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    dot (curl (Pi.single i (centered a (x a) f))) (curl (Pi.single i (centered a (x a) f))) ≤
      320 * r^7 * M^2 := by
  refine (dot_curl_single_le i _).trans ((gradientEnergy_centered_le a hf).trans ?_)
  refine (mul_le_mul_of_nonneg_left (gradientEnergy_le hr hM hf) (by positivity)).trans_eq ?_
  ring

theorem dot_single_le (hr : 0 < r) (j : Fin 3) {L : ℝ} (hL : ∀ y, ‖f y‖ ≤ L)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    dot (Pi.single j f) (Pi.single j f) ≤ 8 * r^3 * L^2 :=
  (dot_single j f).trans_le (integral_sq_le_ball hr hL hf)

theorem dot_single_centered_le (hr : 0 < r) (j a : Fin 3) {L : ℝ} (hL : ∀ y, ‖f y‖ ≤ L)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    dot (Pi.single j (centered a (x a) f)) (Pi.single j (centered a (x a) f)) ≤
      8 * r^5 * L^2 := by
  refine (dot_single_le hr j (norm_centered_le hr a hL hf)
    (centered_zero a (x a) hf)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
