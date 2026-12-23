module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Potential

/-! The kernel properties used near the terminal vertex. It is positive, radially decreasing, and its ball mass grows at most quadratically and is at most linear at small radii. The magnetic profile has them after its value at the origin is set to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter QFTInfra.Foundation
open State Long.Cone.Flow
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t : ℝ} {v : ℕ → ℕ}
  {U V : Space → ℝ} {f : Space → ℝ}

structure Core (U : Space → ℝ) : Prop extends Kern U where
  pos : ∀ x, x ≠ 0 → 0 < U x
  anti : ∀ x y, x ≠ 0 → ‖x‖ ≤ ‖y‖ → U y ≤ U x
  scale : ∀ c t, 1 ≤ c → ball U (c*t) ≤ c^2 * ball U t
  linear : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ball U t ≤ C * t

/-- The value at the origin is not read by any integral. -/
def punch (U : Space → ℝ) (x : Space) : ℝ := if x = 0 then 0 else U x

theorem punch_of_ne {x : Space} (h : x ≠ 0) (U : Space → ℝ) : punch U x = U x := ite_eq_right h

theorem punch_ae (U : Space → ℝ) : punch U =ᵐ[volume] U :=
  off_zero.mono fun _ hx => punch_of_ne hx U

theorem punch_ball (U : Space → ℝ) (t : ℝ) : ball (punch U) t = ball U t :=
  integral_congr_ae (ae_restrict_of_ae (punch_ae U))

theorem tail_punch (U : Space → ℝ) (l : List (Space → ℝ)) (f : Space → ℝ) :
    tail (punch U) l f = tail U l f := by
  have he (x : Space) : ∀ᵐ y : Space, punch U (x-y) = U (x-y) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae (punch_ae U)
  induction l with
  | nil => exact funext fun x => integral_congr_ae ((he x).mono fun y hy => by simp only [hy])
  | cons φ l ih => exact funext fun x => integral_congr_ae ((he x).mono fun y hy => by simp only [hy,ih])

theorem linear_mass {A γ : ℝ} (hγ : γ < 2) (hA : 0 ≤ A) (hi : ∀ t, IntegrableOn U (Metric.ball 0 t))
    (h : ∀ x, x ≠ 0 → ‖x‖ ≤ 1 → U x ≤ A * ‖x‖^(-γ)) :
    ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ball U t ≤ C * t := by
  let W (x : Space) : ℝ := (‖x‖^2)⁻¹
  have hW (t : ℝ) : IntegrableOn W (Metric.ball 0 t) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity),one_mul,Real.rpow_neg (norm_nonneg _)]
      simp [W]
    exact ((continuous_id.norm.pow 2).measurable.inv).aestronglyMeasurable
  refine ⟨A * ball W 1,fun t ht ht' => ?_⟩
  have hs : ball W t = t * ball W 1 := by
    have he := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space) W (Metric.ball (0:Space) 1) ht
    rw [smul_ball ht.ne',smul_zero,Real.norm_of_nonneg ht.le,mul_one,finrank_euclideanSpace_fin,
      smul_eq_mul,inv_mul_eq_div,eq_div_iff (by positivity)] at he
    rw [ball,← he,ball]
    have hc (x : Space) : W (t • x) = (t^2)⁻¹ * W x := by
      simp only [W,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,mul_inv]
    simp only [hc]
    rw [integral_const_mul]
    field_simp
  calc
    ball U t ≤ A * ball W t := by
      rw [ball,ball,← integral_const_mul]
      refine integral_mono_ae (hi t) ((hW t).const_mul A) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae off_zero] with x hx h0
      have hn := norm_pos_iff.mpr h0
      have h1 := (mem_ball_zero_iff.mp hx).le.trans ht'
      refine (h x h0 h1).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [show W x = ‖x‖^(-(2:ℝ)) by rw [Real.rpow_neg hn.le]; simp [W]]
      exact Real.rpow_le_rpow_of_exponent_ge hn h1 (by linarith)
    _ = _ := by rw [hs]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
