module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix

/-! At the three-halves endpoint the ordinary prefix maximum cannot
grow with any positive power. A gain in the second harmonic would
force such growth through the finite stopping estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Filter NonGaussian Budget IntegerCharge
open scoped Topology

variable {ν : State} {z : UnitFn}

/-- Every positive power eventually exceeds the normalized prefix
maximum when the full-mesh dimension is three quarters. -/
theorem not_prefixGrowth (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4))) :
    ¬Growth.PrefixGrowth ν := by
  rintro ⟨ε, c, hε, hc, hp⟩
  have hupper : ∀ᶠ n : ℕ in atTop, dyadicLog (boxSum ν) n ≤ 0 + (3 / 2 + ε / 2) * n := by
    filter_upwards [(ordinary_slope h hg).eventually_le_const
      (lt_add_of_pos_right (3 / 2 : ℝ) (half_pos hε)), eventually_gt_atTop 0] with n hn hn'
    rw [zero_add]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn
  obtain ⟨C, hC, hx⟩ := Growth.boxSum_le_of_dyadic_log h.free (by positivity) hupper
  have ht : Tendsto (fun R : ℕ => (R : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨R, hR, hr⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop (C / c))).exists
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := (hp R hR).trans (Growth.prefixMaximum_le_power (half_pos hε).le hC.le hx (by omega))
  rw [← add_halves ε, Real.rpow_add hR', ← mul_assoc] at hu
  rw [add_halves] at hu
  exact ((div_lt_iff₀' hc).mp hr).not_ge ((mul_le_mul_iff_left₀ (by positivity)).mp hu)

/-- Only a subsequence lower bound, with any positive loss, is needed
to select the two scales. Its failure would give a uniform power saving. -/
theorem charge_lower_of_growth (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4)))
    (hgrowth : Growth.PowerBound ν → Growth.PrefixGrowth ν) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, -(3 / 2 + ε) * n ≤ dyadicLog (B ν) n := by
  intro ε hε
  by_contra hn
  apply not_prefixGrowth h hg
  apply hgrowth
  apply Growth.powerBound_of_dyadic_log h.free (D := 0) (half_pos hε)
  have hs := (ordinary_slope h hg).eventually_const_le
    (sub_lt_self (3 / 2 : ℝ) (half_pos hε))
  filter_upwards [not_frequently.mp hn, hs, eventually_gt_atTop 0] with n hb hx hn'
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn')] at hx
  change dyadicLog (B ν) n - _ ≤ _
  linarith only [not_le.mp hb, hx]

/-- An implication between two purely lattice estimates suffices for
the record selection at the three-quarters endpoint. -/
theorem records_of_growth (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4)))
    (hgrowth : Growth.PowerBound ν → Growth.PrefixGrowth ν) : Records ν :=
  records_of_lower h hg (charge_lower_of_growth h hg hgrowth)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
