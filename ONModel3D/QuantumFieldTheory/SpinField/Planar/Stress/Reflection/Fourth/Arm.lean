module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Kernel
import Mathlib.Tactic.Positivity

/-!
# Recovering the complete angle table

Use the comparison with one recovered coordinate on every bond table
where it is available. Charge only the common failure event to the
four-arm probability. The two coordinate records need no joint density
ratio bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Arm

open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)

variable {a : ℝ}

theorem sum_integral_kernel (A : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration 2))
    {F : Observable} (hF : IsBoundedObservable F) :
    (∑ ω : BondState A, ∫ σ, F σ * kernel ω σ ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  rw [← integral_finsetSum Finset.univ
    (fun ω _ => (hF.mul (.of_continuous (continuous_kernel ω))).integrable μ)]
  exact integral_congr_ae (Eventually.of_forall fun σ => by dsimp only; rw [← Finset.mul_sum, sum_kernel, mul_one])

theorem armEstimate (he : UncoloredBound) (hb : BandBound a) : ArmEstimate a := by
  classical
  obtain ⟨D, hD, hd⟩ := he
  obtain ⟨C, hC, hc⟩ := hb
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hd, hc] with t ht ht' L hL
  filter_upwards [ht L hL] with n hn F hm hs hv
  have hp (σ) : 0 ≤ F σ := by rcases hv σ with h | h <;> simp [h]
  have hu (σ) : F σ ≤ 1 := by rcases hv σ with h | h <;> simp [h]
  have hf : IsBoundedObservable F :=
    ⟨hm, 1, fun σ => (abs_of_nonneg (hp σ)).le.trans (hu σ)⟩
  have hn' (ω : BondState (window t L)) :
      (∫ σ, F σ * kernel ω σ ∂(punctured t (4 * L)).toMeasure) ≤
        D * (∫ σ, F σ * kernel ω σ ∂(punctured t n).toMeasure) +
          if Bad (64 * t) L ω then
            (∫ σ, kernel ω σ ∂(punctured t (4 * L)).toMeasure) else 0 := by
    by_cases hw : Bad (64 * t) L ω
    · rw [ite_eq_left hw]
      have hx := IsBoundedObservable.of_continuous (continuous_kernel ω)
      refine le_add_of_nonneg_of_le (mul_nonneg hD.le
        (integral_nonneg fun σ => mul_nonneg (hp σ) (kernel_nonneg ω σ))) ?_
      exact integral_mono ((hf.mul hx).integrable _) (hx.integrable _)
        fun σ => mul_le_of_le_one_left (kernel_nonneg ω σ) (hu σ)
    · rw [ite_eq_right hw, add_zero]
      exact hn ω hw F hf hs hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hn' ω
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_integral_kernel _ _ hf, sum_integral_kernel _ _ hf] at hsum
  exact hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg hp))
    ((ht' L hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
