module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Real
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Tilt

/-! A second-order inequality from real-field covariance, before expanding the noise directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ} {w : V → ℝ} {b : Fin N}


theorem quadratic (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hp : ∀ y, 0 < f y) (hb : Pair.Flat b f)
    (hz : ∀ i, h i b = 0) (hw : ∀ i, 0 ≤ w i) {D R : (V → SpinSpace N) → ℝ}
    (hD : Continuous D) (hR : Continuous R) (ha : ∀ t, Admissible (tilt f D R t)) :
    mass J h f 1 * defect J h b w (fun y => f y * (D y ^ 2 - R y)) ≤
      2 * (first J h b w (fun y => f y * D y)) ^ 2 := by
  have h₀ : tilt f D R 0 = f := by ext; simp [tilt]
  have h₁ : tiltSlope f D R 0 = fun y => f y * D y := by ext; simp [tiltSlope,h₀]
  have hM := mass_lens (J := J) (h := h)
  have hF := first_lens (J := J) (h := h) b w
  have hA := defect_lens (h := h) hJ0 b w
  have ht (t : ℝ) : Continuous (tilt f D R t) :=
    (cont_tilt hf.continuous hD hR).comp (continuous_const.prodMk continuous_id)
  have h₂ := second_le (averaged_slope hf.continuous hD hR hM)
    (averaged_slope hf.continuous hD hR hF) (averaged_slope hf.continuous hD hR hA)
    (averaged_second hf.continuous hD hR hM) (averaged_second hf.continuous hD hR hF)
    (averaged_second hf.continuous hD hR hA)
    (by rw [h₀]; exact mass_pos hf.continuous hp fun _ => one_ne_zero)
    (by rw [h₀]; exact first_zero hJ hf hb hz w)
    (by rw [h₀]; exact defect_zero hJ hf hb hz w)
    (fun t => variance_le hJ hJ0 (ha t) (ht t) b hw)
  rwa [h₀,h₁] at h₂

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
