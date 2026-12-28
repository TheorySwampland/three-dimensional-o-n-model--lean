module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent

/-! The common width covers both original cutoffs. The full table
used for the wall comparison fits into the same support allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter

namespace Nets

variable {h : ℕ → ℝ} {A K : ℝ} {n m : ℕ} {N : Nets}

theorem Scheduled.room (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    (hK : 2040 ≤ K) : 6 * N.reach ≤ 2 * reportRadius h K A m := by
  have hp : 4 ≤ Mesh.length h m := hs.fine ▸ N.length_four true
  have ht := hs.one hA
  have hu : 1 ≤ Mesh.length h m * Mesh.depth A (h m) :=
    one_le_mul_of_one_le_of_one_le (by linarith) ht
  have hR := Nat.ceil_lt_add_one (show 0 ≤ 204 * Mesh.length h m * Mesh.depth A (h m)
    by positivity)
  have hh := (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hu)).trans
    (show K * (Mesh.length h m * Mesh.depth A (h m)) ≤ (reportRadius h K A m : ℝ)
      by rw [← mul_assoc]; exact Nat.le_ceil _)
  rw [hs.reach_eq]
  change 6 * ⌈204 * Mesh.length h m * Mesh.depth A (h m)⌉₊ ≤ 2 * reportRadius h K A m
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [hR,hh,hu]

theorem depth_ratio_of_lt (ha : Adjacent h n m) (hA : 0 < A) {C : ℝ} (hC : 1 < C)
    (hh : Real.log 2 / (C ^ A⁻¹ - 1) ≤ Real.log (1 / h n)) :
    Mesh.depth A (h m) ≤ C * Mesh.depth A (h n) := by
  have hn := ha.fine.trans_le ha.decrease
  have hc := zero_lt_one.trans hC
  have h₂ : (1 : ℝ) < C ^ A⁻¹ := Real.one_lt_rpow hC (by positivity)
  have h₁ := (div_le_iff₀ (sub_pos.mpr h₂)).mp hh
  have hp : 0 < h m := ha.fine
  have ht : 1 / h m ≤ 2 * (1 / h n) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp hn,one_mul]
    exact ha.close
  have hv := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by norm_num) (by positivity)] at hv
  have hx : 1 + Real.log (1 / h m) ≤ C ^ A⁻¹ * (1 + Real.log (1 / h n)) := by
    linarith only [h₁,h₂,hv]
  have hn' := Real.log_nonneg ((one_le_div hn).mpr ha.coarse)
  have hm' := Real.log_nonneg ((one_le_div hp).mpr (ha.decrease.trans ha.coarse))
  refine (Real.rpow_le_rpow (by positivity) hx hA.le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (by positivity),← Real.rpow_mul (zero_le_one.trans hC.le),
    inv_mul_cancel₀ hA.ne',Real.rpow_one]
  rfl

/-- An adjacent pair is eventually close enough to compare clipping
errors at either original depth to one common exponential rate. -/
theorem ratio_eventually {α κ : ℝ} (hpair : Parameters α κ) (hA : 0 < A)
    {C : ℝ} (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Adjacent (reportScale α κ) n m →
      Mesh.depth A (reportScale α κ m) ≤ C * Mesh.depth A (reportScale α κ n) := by
  have hh := reportScale_bound hpair.alpha hpair.kappa
  filter_upwards [hh.tendsto_log.eventually_ge_atTop (Real.log 2 / (C ^ A⁻¹ - 1))]
    with n hn m hm
  exact depth_ratio_of_lt hm hA hC hn

theorem depth_ratio (ha : Adjacent h n m) (hA : 0 < A)
    (hh : Real.log 2 / ((2 : ℝ) ^ A⁻¹ - 1) ≤ Real.log (1 / h n)) :
    Mesh.depth A (h m) ≤ 2 * Mesh.depth A (h n) :=
  depth_ratio_of_lt ha hA (by norm_num : (1:ℝ) < 2) hh

theorem depth_ratio_eventually {α κ : ℝ} (hpair : Parameters α κ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Adjacent (reportScale α κ) n m →
      Mesh.depth A (reportScale α κ m) ≤ 2 * Mesh.depth A (reportScale α κ n) :=
  ratio_eventually hpair hA (by norm_num : (1:ℝ) < 2)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
