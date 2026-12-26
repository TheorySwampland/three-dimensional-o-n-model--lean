module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Definition

/-! On a branch whose observed radii stay between one half and two,
the logarithmic Bessel ratio varies by a constant times the time step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

open Bessel (I psi)

def logRatio (j : ℕ) (x : ℝ) := Real.log (I x j) - Real.log (I x 0)

theorem derivative {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasDerivAt (logRatio j) (psi x j / x - psi x 0 / x) x :=
  (Bessel.hasDerivAt_log_I hx j).sub (Bessel.hasDerivAt_log_I hx 0)

theorem slope_bound (hΔ : 0 < Δ) {x : ℝ} (hx : 1 / (4*Δ) ≤ x) (j : ℕ) :
    ‖psi x j / x - psi x 0 / x‖ ≤ 48 * (j:ℝ)^2 * Δ^2 := by
  have h : 0 < x := (by positivity : 0 < 1 / (4*Δ)).trans_le hx
  have hp := sub_nonneg.mpr (Bessel.psi_mono h (Nat.zero_le j))
  rw [Real.norm_eq_abs, ← sub_div, abs_of_nonneg (div_nonneg hp h.le)]
  calc
    _ ≤ 3 * (j:ℝ)^2 / x / x :=
      div_le_div_of_nonneg_right (Bessel.psi_sub_le h j) h.le
    _ ≤ 3 * (j:ℝ)^2 / (1/(4*Δ)) / (1/(4*Δ)) := by gcongr
    _ = _ := by field_simp; ring

theorem logRatio_bound (hΔ : 0 < Δ) {x y : ℝ}
    (hx : 1 / (4*Δ) ≤ x) (hy : 1 / (4*Δ) ≤ y) (j : ℕ) :
    |logRatio j x - logRatio j y| ≤ 48 * (j:ℝ)^2 * Δ^2 * |x-y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Ici (1 / (4*Δ))) :=
    (derivative ((by positivity : 0 < 1 / (4*Δ)).trans_le hz) j).hasDerivWithinAt
      (s := Set.Ici (1 / (4*Δ)))
  have hu (z : ℝ) (hz : z ∈ Set.Ici (1 / (4*Δ))) := slope_bound hΔ hz j
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (1 / (4*Δ))).norm_image_sub_le_of_norm_hasDerivWithin_le hd hu hy hx

theorem exp_logRatio {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.exp (logRatio j x) = I x j / I x 0 := by
  rw [logRatio, Real.exp_sub, Real.exp_log (Bessel.I_pos hx j), Real.exp_log (Bessel.I_pos hx 0)]

theorem ratio_bound (hΔ : 0 < Δ) {x y : ℝ}
    (hx : 1 / (4*Δ) ≤ x) (hy : 1 / (4*Δ) ≤ y) (hxy : |x-y| ≤ 4*d/Δ) (j : ℕ) :
    I x j / I x 0 ≤ Real.exp (192*(j:ℝ)^2*Δ*d) * (I y j / I y 0) := by
  have hm : 0 < 1 / (4*Δ) := by positivity
  rw [← exp_logRatio (hm.trans_le hx), ← exp_logRatio (hm.trans_le hy), ← Real.exp_add,
    Real.exp_le_exp, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans ((logRatio_bound hΔ hx hy j).trans ?_)
  exact (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 48 * (j:ℝ)^2 * Δ^2)).trans_eq
    (by field_simp; ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
