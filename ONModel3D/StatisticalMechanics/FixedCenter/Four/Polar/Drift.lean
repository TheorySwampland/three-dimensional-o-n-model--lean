module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Drift

/-! The likelihood of the constant drift depends only on the
last observation. At a real shift it is the branch factor of the Gaussian
subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

theorem tilt_pos (s : ℝ) (D Z : ℂ) : 0 < tilt s D Z := Real.exp_pos _

theorem tilt_zero (s : ℝ) (Z : ℂ) : tilt s 0 Z = 1 := by simp [tilt]

theorem tilt_branch (s : ℝ) (A C Z : ℂ) :
    (tilt s (A * conj C) Z : ℂ) = Normal.branch s 0 A C Z := by
  rw [tilt, Normal.branch, Normal.dot_mul, Normal.dot_zero, norm_mul, Complex.norm_conj,
    Complex.ofReal_exp, Complex.ofReal_sub]
  congr 3
  ring

theorem density_drift (hΔ : 0 < Δ) (D : ℂ) (z : Fin m → ℂ) :
    density Δ D z = density Δ 0 z * tilt (m * Δ) D (last z) := by
  have h (i : Fin m) : Normal.pdf Δ ((Δ:ℂ) * D) (increment z i) =
      Normal.pdf Δ 0 (increment z i) *
        Real.exp ((increment z i * conj D).re - Δ * ‖D‖^2 / 2) := by
    simpa only [zero_add, sub_zero] using Normal.pdf_shift hΔ 0 D (increment z i)
  simp only [density, h, prod_mul_distrib, mul_zero, ← Real.exp_sum, tilt]
  rw [sum_sub_distrib, ← Complex.re_sum, ← Finset.sum_mul, sum_increment, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

theorem density_branch (hΔ : 0 < Δ) (A C : ℂ) (z : Fin m → ℂ) :
    (density Δ (A * conj C) z : ℂ) =
      (density Δ 0 z : ℂ) * Normal.branch (m * Δ) 0 A C (last z) := by
  rw [density_drift hΔ, Complex.ofReal_mul, tilt_branch]

theorem continuous_tilt (s : ℝ) : Continuous (Function.uncurry (tilt s)) := by
  unfold Function.uncurry tilt
  fun_prop

theorem law_drift (m : ℕ) (hΔ : 0 < Δ) (D : ℂ) :
    law m Δ D = (law m Δ 0).withDensity
      (fun z => ENNReal.ofReal (tilt (m * Δ) D (last z))) := by
  have ht : Continuous (fun z : Fin m → ℂ => tilt (m * Δ) D (last z)) :=
    (continuous_tilt _).comp (continuous_const.prodMk continuous_last)
  rw [law_eq m hΔ, law_eq m hΔ, ← withDensity_mul volume
    (continuous_density Δ 0).measurable.ennreal_ofReal ht.measurable.ennreal_ofReal]
  refine congrArg (Measure.withDensity volume) (funext fun z => ?_)
  rw [density_drift hΔ D, ENNReal.ofReal_mul (density_pos hΔ _ _).le]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
