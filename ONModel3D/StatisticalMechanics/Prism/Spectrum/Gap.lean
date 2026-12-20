module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Pressure
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Comparing the symmetric secant with a slope gap or a single finite
cross ratio, prism/sampling.md, lines 1–16 and 102–113. The integer
half-window has width L or L−1. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open Finset

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X) {L r : ℕ}

theorem secant_le_gap (hr : 0 < r) (hrL : r < L) :
    A.secant L r ≤ slope A.pressure (2*L+2*r) - slope A.pressure (2*L-2*r) := by
  have he := (second_difference_bound A.monotone_slope (show 2*r ≤ 2*L by omega)).2
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  exact (div_le_iff₀' (mul_pos zero_lt_two (Nat.cast_pos.mpr hr))).mpr he

theorem half_secant_le_cross (hL : 2 ≤ L) :
    A.secant L (L/2) ≤ cross A.pressure L L / ((L : ℝ) - 1) := by
  let m := 2 * (L/2)
  have hm : m ≤ L := by unfold m; omega
  have hc : cross A.pressure (2*L-m) m ≤ cross A.pressure L L := by
    rw [cross_eq_sum, cross_eq_sum]
    calc
      _ ≤ ∑ j ∈ range m, (slope A.pressure (L+L+j) - slope A.pressure (L+j)) := by
        exact sum_le_sum fun j _ => sub_le_sub (A.monotone_slope (by omega))
          (A.monotone_slope (by omega))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm) fun j _ _ =>
        sub_nonneg.mpr (A.monotone_slope (by omega))
  have hp : 0 < (L : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < L by omega))
  have hw : (L : ℝ) - 1 ≤ (m : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show L ≤ m + 1 by unfold m; omega)
  rw [A.secant_eq_cross (show L/2 < L by omega), ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← Nat.cast_mul]
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg m)).trans
    (div_le_div_of_nonneg_left (cross_nonneg A.monotone_slope L L) hp hw)

theorem half_secant_le (hL : 2 ≤ L) {q : ℝ} (hq : ∀ m, cross A.pressure L m ≤ q) :
    A.secant L (L/2) ≤ q / ((L : ℝ) - 1) := by
  have hp : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  exact (A.half_secant_le_cross hL).trans (div_le_div_of_nonneg_right (hq L) (sub_nonneg.mpr hp))

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
