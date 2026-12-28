module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Threshold

/-! The same-color Wick upper bound kills the vacuum term exactly.
Each remaining pairing spans the two radial groups twice. This excludes
all energies below `2Δ` in the two even measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing Collision
open Mobius Spectrum MeasureTheory Filter
open scoped Topology

namespace Wick

private theorem power (Δ : ℝ) (a b : ℂ) :
    powerKernel Δ (point a) (point b) = ‖a - b‖ ^ (-2 * Δ) := by
  have he : point a - point b = point (a - b) :=
    sub_eq_iff_eq_add.mpr (by rw [← point_add, sub_add_cancel])
  rw [powerKernel, he, point_radius]

/-- Cost of the two nonvacuum Wick pairings at radius at most one half. -/
def cost (Δ : ℝ) : ℝ := 2 * 4 ^ (2 * Δ) * ((1 / 2 : ℝ) ^ (-2 * Δ)) ^ 2

private theorem price {Δ : ℝ} (hd : 0 < Δ) {ξ : ℂ} (hξ : ξ ≠ 0) (h : ‖ξ‖ ≤ 1 / 2) :
    (4 * ‖ξ‖) ^ (2 * Δ) * wickSum
      (fun i j => powerKernel Δ (point (frame ξ i)) (point (frame ξ j))) ≤
      1 + cost Δ * ‖ξ‖ ^ (2 * Δ) := by
  let C (i j : Fin 4) := ‖frame ξ i - frame ξ j‖ ^ (-2 * Δ)
  let A : ℝ := (1 / 2 : ℝ) ^ (-2 * Δ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hn (i j) : 0 ≤ C i j := Real.rpow_nonneg (norm_nonneg _) _
  have hcross (i j) (hi : ‖frame ξ i‖ ≤ 1 / 2) (hj : ‖frame ξ j‖ = 1) :
      C i j ≤ A := by
    apply Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) _ (by linarith)
    have hdist := norm_sub_norm_le (frame ξ j) (frame ξ i)
    rw [norm_sub_rev] at hdist
    linarith
  have h₀ : ‖frame ξ 0‖ ≤ 1 / 2 := by simpa [frame] using h
  have h₁ : ‖frame ξ 1‖ ≤ 1 / 2 := h
  have h₂ : ‖frame ξ 2‖ = 1 := norm_one
  have h₃ : ‖frame ξ 3‖ = 1 := by simp [frame]
  have hp : 0 < 4 * ‖ξ‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hξ)
  have hv : (4 * ‖ξ‖) ^ (2 * Δ) * (C 0 1 * C 2 3) = 1 := by
    unfold C
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← paired, paired_frame,
      ← Real.rpow_add hp, show 2 * Δ + -2 * Δ = 0 by ring, Real.rpow_zero]
  have h₄ := mul_le_mul (hcross 0 2 h₀ h₂) (hcross 1 3 h₁ h₃) (hn 1 3) hA
  have h₅ := mul_le_mul (hcross 0 3 h₀ h₃) (hcross 1 2 h₁ h₂) (hn 1 2) hA
  simp only [power]
  change (4 * ‖ξ‖) ^ (2 * Δ) * wickSum C ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h₄ _) h₅)
    (Real.rpow_pos_of_pos hp (2 * Δ)).le).trans_eq ?_
  rw [mul_add, mul_add, hv, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  unfold A cost
  ring

end Wick

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ} {μ : Spectrum}

theorem Resolution.axis_integrable (h : Resolution (K 4) Δ μ) {r : ℝ}
    (hr : 0 < r) (hu : r < 1) (g : Sector) :
    Integrable (fun x => r ^ x.1) (μ g) :=
  (h.integrable _ (interior_real hr hu) g).congr
    (Eventually.of_forall (partialWave_real hr))

theorem Resolution.axis_bound (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ)
    (hd : 0 < Δ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    (∫ x, r ^ x.1 ∂μ .singlet) + (∫ x, r ^ x.1 ∂μ .charged) / 2 ≤
      Wick.cost Δ * r ^ (2 * Δ) := by
  have hi := interior_real hr (by linarith)
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hb := (Wick.bound h hm hk hw hu hi).trans (Wick.price hd hi.1 (he.trans_le hr'))
  simp only [value, reduceCtorEq, ite_true, ite_false, zero_add, partialWave_real hr, he] at hb
  linarith

/-- The neutral scalar and the charge-two scalar both lie above the
two-leg floor, using only a fourth-moment inequality on the same field. -/
theorem Resolution.even_floor (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ)
    (hd : 0 < Δ) (g : Sector) (hg : g ≠ .odd) :
    ∀ᵐ x ∂μ g, 2 * Δ ≤ x.1 := by
  apply threshold_of_power (C := 2 * Wick.cost Δ)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr hr'
  change 0 < r at hr
  refine ⟨h.axis_integrable hr (by linarith) g, ?_⟩
  have hb := h.axis_bound hm hk hw hu hd hr hr'.le
  have hn (a : Sector) : 0 ≤ ∫ x, r ^ x.1 ∂μ a :=
    integral_nonneg fun _ => (Real.rpow_pos_of_pos hr _).le
  cases g
  · linarith [hn .singlet, hn .charged]
  · exact (hg rfl).elim
  · linarith [hn .singlet]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
