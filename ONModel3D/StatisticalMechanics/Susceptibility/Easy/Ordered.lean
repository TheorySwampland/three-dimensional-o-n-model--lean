module

public import ONModel3D.StatisticalMechanics.Susceptibility.Common
import ONModel3D.StatisticalMechanics.PhaseDiagram.PureTwoPoint

/-! In the ordered case of response/annulus.md (1), the axial correlation
converges to the squared spontaneous magnetization. Keeping the origin
alone in the box sum suffices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy

open Filter PhaseDiagram
open QuantumFieldTheory.SpinField.Critical (one_le_susceptibility)

variable {N : ℕ+} {β : ℝ}

theorem ordered (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : spontaneousMagnetization N β ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation (isotropicState N β) (Pi.single k (R : ℤ)) *
        boxSum (isotropicState N β) R := by
  obtain ⟨μ, hμ, he⟩ := exists_ergodic_maximizer N β
  have ht := tendsto_spinTwoPoint_of_pure hμ.2.1 (ergodic_pure_of_two_le hN hβ hμ) hμ.1
  rw [Threshold.equal_kernel hN hβ hμ.2.1 hμ.1, he] at ht
  have hp := sq_pos_of_ne_zero hm
  refine ⟨spontaneousMagnetization N β ^ 2 / 2, half_pos hp, eventually_all.mpr fun k => ?_⟩
  have hi : Function.Injective (fun R : ℕ => (Pi.single k (R : ℤ) : Site)) :=
    (Pi.single_injective k).comp Int.ofNat_injective
  have ha := ht.comp (hi.tendsto_cofinite.mono_left atTop_le_cofinite)
  filter_upwards [ha.eventually_const_lt (half_lt_self hp), eventually_gt_atTop 0] with R hR hr
  have hx := one_le_susceptibility (Threshold.isotropic_bound hN hβ).nonneg R
  have hl := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hr : (0 : ℝ) < R)).trans
    (sub_le_self _ zero_le_one)
  rw [mul_comm _ (Real.log _)]
  refine (mul_le_mul_of_nonneg_right hl (half_pos hp).le).trans ?_
  exact (mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) ((half_pos hp).le.trans hR.le)) hx)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy
