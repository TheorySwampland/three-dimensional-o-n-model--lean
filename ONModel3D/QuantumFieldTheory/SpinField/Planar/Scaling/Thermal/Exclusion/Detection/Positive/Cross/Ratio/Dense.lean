module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! Dilation by two and by three generates a dense set of times on
the logarithmic axis. Here the only arithmetic input is parity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Real

theorem dense_log {S : AddSubgroup ℝ} (h₂ : log 2 ∈ S) (h₃ : log 3 ∈ S) :
    Dense (S : Set ℝ) := by
  have hs : AddSubgroup.closure {log 2,log 3} ≤ S :=
    by rw [AddSubgroup.closure_le]; exact Set.pair_subset_iff.mpr ⟨h₂,h₃⟩
  refine Dense.mono hs (dense_addSubgroupClosure_pair_iff.mpr ?_)
  rintro ⟨q,hq⟩
  have h₂' : 0 < log 2 := log_pos (by norm_num)
  have h₃' : 0 < log 3 := log_pos (by norm_num)
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast q.den_nz) h₃'.ne'] at hq
  have he : (2:ℝ)^q.den = 3^q.num.natAbs := by
    apply log_injOn_pos (by exact pow_pos (by norm_num) _) (by exact pow_pos (by norm_num) _)
    rw [log_pow,log_pow,Nat.cast_natAbs,Int.cast_abs,← abs_of_pos h₃',← abs_mul,hq,
      abs_of_pos (mul_pos h₂' (by exact_mod_cast q.den_pos)),mul_comm]
  have hc : (2:ℕ)^q.den = 3^q.num.natAbs := by exact_mod_cast he
  have hd : (2:ℕ) ∣ 3^q.num.natAbs := hc ▸ dvd_pow_self 2 q.den_nz
  exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
