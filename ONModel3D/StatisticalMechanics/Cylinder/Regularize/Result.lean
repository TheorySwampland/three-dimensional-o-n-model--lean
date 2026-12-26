module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Series

/-! Uniform truncation of the oscillator test, including arbitrary
transverse translations, by stabilizer probability kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open Filter Restriction Model

variable {N d L : ℕ+} {R : Action N d} {r : ℕ}

theorem partition_error (hR : IsType R) (hr : 0 < r) (n : ℕ) (g : GroupO N) (y : Square L) :
    ‖K R g 1 (Fock.partition r (Fock.translation y)) -
      K R g (Smoothing.average (Smoothing.kernel N n) R)
        (Fock.partition r (Fock.translation y))‖ ≤ ∑' a, weighted N r n a := by
  have hs := (K_partition hR hr g 1 y).sub
    (K_partition hR hr g (Smoothing.average (Smoothing.kernel N n) R) y)
  refine hs.norm_le_of_bounded (summable_weighted N hr n).hasSum fun a => ?_
  rw [← mul_sub, norm_mul, Fock.norm_phase (Fock.translation_norm y), mul_comm]
  exact mul_le_mul_of_nonneg_right (character_error hR g n a) (Real.exp_pos _).le

theorem partition (N : ℕ+) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      ∀ (g : GroupO N) (L : ℕ+) (y : Square L),
        ‖K R g 1 (Fock.partition r (Fock.translation y)) -
          K R g (Smoothing.average (Smoothing.kernel N n) R)
            (Fock.partition r (Fock.translation y))‖ < ε := by
  filter_upwards [(sum_zero N hr).eventually (gt_mem_nhds hε)] with n hn
  exact fun _ _ hR g _ y => (partition_error hR hr n g y).trans_lt hn

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
