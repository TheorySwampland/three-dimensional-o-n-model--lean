module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complex powers of the two null factors. Splitting the factors
keeps each branch in the right half-plane and resolves the two
timelike phases separately at the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical QFTInfra.Foundation Complex Filter Set
open Projection.Inversion (plane interval)
open UniqueCFT.Diamond (minkowski)
open scoped Real Topology ComplexConjugate

variable {s : ℂ} {Δ c r t ε : ℝ} {x y : Point 2}

def wave (Δ c r : ℝ) (s : ℂ) : ℂ :=
  c * ((s + r * I) ^ ((-Δ : ℝ) : ℂ) * (s - r * I) ^ ((-Δ : ℝ) : ℂ))

theorem wave_diff (hs : 0 < s.re) (Δ c r : ℝ) : DifferentiableAt ℂ (wave Δ c r) s := by
  refine (differentiableAt_const (c : ℂ)).mul
    (((differentiableAt_id.add_const ((r : ℂ) * I)).cpow_const ?_).mul
      ((differentiableAt_id.sub_const ((r : ℂ) * I)).cpow_const ?_))
  · exact Or.inl (by simpa using hs)
  · exact Or.inl (by simpa using hs)

theorem wave_real (ht : 0 < t) (Δ c r : ℝ) :
    wave Δ c r t = (c * (t ^ 2 + r ^ 2) ^ (-Δ) : ℝ) := by
  let z : ℂ := (t : ℂ) + r * I
  have hc : (t : ℂ) - r * I = conj z := by simp [z, sub_eq_add_neg]
  have ha : arg z ≠ π := fun he => ht.not_ge (by simpa [z] using (arg_eq_pi_iff.mp he).1.le)
  have hn : ‖z‖ ^ 2 = t ^ 2 + r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [z, sq]
  rw [wave, hc, conj_cpow _ _ ha, conj_ofReal, mul_conj, normSq_eq_norm_sq, norm_cpow_real]
  have he : (‖z‖ ^ (-Δ)) ^ 2 = (‖z‖ ^ 2) ^ (-Δ) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg z), ← Real.rpow_natCast_mul (norm_nonneg z),
      mul_comm]
  change c * (((‖z‖ ^ (-Δ)) ^ 2 : ℝ) : ℂ) = _
  rw [he, hn, ofReal_mul]

def kernel (Δ c ε : ℝ) (x y : Point 2) :=
  wave Δ c ‖plane (x - y)‖ ((ε : ℂ) + ((x 0 - y 0 : ℝ) : ℂ) * I)

private theorem split (ε t r : ℝ) :
    ((ε : ℂ) + t * I + r * I) = (ε : ℂ) + ((t + r : ℝ) : ℂ) * I ∧
    ((ε : ℂ) + t * I - r * I) = (ε : ℂ) + ((t - r : ℝ) : ℂ) * I := by
  push_cast
  constructor <;> ring

theorem factorization (x y : Point 2) :
    minkowski (x - y) (x - y) =
      (x 0 - y 0 + ‖plane (x - y)‖) * (x 0 - y 0 - ‖plane (x - y)‖) := by
  rw [interval, sq_abs, Pi.sub_apply]
  ring

private theorem pure_norm (ε t : ℝ) : |t| ≤ ‖(ε : ℂ) + t * I‖ := by
  simpa using abs_im_le_norm ((ε : ℂ) + t * I)

theorem kernel_norm (hΔ : 0 ≤ Δ) (c ε : ℝ) (hn : minkowski (x - y) (x - y) ≠ 0) :
    ‖kernel Δ c ε x y‖ ≤ |c| * |minkowski (x - y) (x - y)| ^ (-Δ) := by
  unfold kernel wave
  rw [(split _ _ _).1, (split _ _ _).2, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    norm_cpow_real, norm_cpow_real, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  apply Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hn) _ (neg_nonpos.mpr hΔ)
  rw [factorization, abs_mul]
  exact mul_le_mul (pure_norm _ _) (pure_norm _ _) (abs_nonneg _) (norm_nonneg _)

theorem kernel_limit (Δ c : ℝ) (hn : minkowski (x - y) (x - y) ≠ 0) :
    Tendsto (fun ε => kernel Δ c ε x y) (𝓝[>] 0) (𝓝 (kernel Δ c 0 x y)) := by
  rw [factorization] at hn
  have hu (t : ℝ) (ht : t ≠ 0) :
      ContinuousAt (fun ε : ℝ => ((ε : ℂ) + t * I) ^ ((-Δ : ℝ) : ℂ)) 0 := by
    refine (continuousAt_cpow_const ?_).comp
      (continuous_ofReal.continuousAt.add_const ((t : ℂ) * I))
    exact Or.inr (by simpa using ht)
  simp only [kernel, wave, (split _ _ _).1, (split _ _ _).2]
  exact (continuousAt_const.mul ((hu _ (left_ne_zero_of_mul hn)).mul
    (hu _ (right_ne_zero_of_mul hn)))).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
