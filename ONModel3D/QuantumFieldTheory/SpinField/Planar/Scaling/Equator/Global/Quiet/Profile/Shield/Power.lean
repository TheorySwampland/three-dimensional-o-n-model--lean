module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Borel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A tolerance determined by the desired power works at every
separation and every initial lattice width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open Sphere.Barrier (Power.choose Shell.loss)

theorem power (m : ℕ) :
    ∃ k : ℝ, 1 < k ∧ ∀ q : ℕ, 2 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1024^2*q ≤ d →
        ∃ n : ℕ, 1024 * radius q (n+1) ≤ d ∧ attenuation k n ≤ C / (d:ℝ)^m := by
  obtain ⟨ε,hε,h⟩ := Power.choose m
  have he : 1 < 1+ε := lt_add_of_pos_right _ hε
  have hpos : 0 < Shell.loss (1+ε) := mul_pos (pow_pos (zero_lt_one.trans he) _)
    (sub_pos.mpr (one_lt_mul_of_lt_of_le he he.le))
  obtain ⟨k,hk,hk'⟩ := choose_factor hpos
  refine ⟨k,hk,fun q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := h (1024^2*q) (by omega)
  have hk₀ := zero_lt_one.trans hk
  have ht : 0 < totalCost k := by unfold totalCost entryCost terminalCost; positivity
  refine ⟨Real.sqrt (totalCost k) * C,mul_pos (Real.sqrt_pos.mpr ht) hC,fun d hd => ?_⟩
  obtain ⟨n,hn,hb⟩ := hc d (Nat.cast_le.mpr hd)
  refine ⟨n,?_,?_⟩
  · rw [show 1024 * radius q (n+1) = 1024^n * (1024^2*q) by rw [radius,pow_succ]; ring]
    exact_mod_cast hn
  · rw [attenuation,Real.sqrt_mul ht.le,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_sqrt ((pow_le_pow_left₀ (factor_nonneg hk) hk' n).trans hb)).trans_eq
      (Real.sqrt_sq (by positivity))

theorem radius_mul {q d n : ℕ} (h : 1024 * radius q (n+1) ≤ d) (N : ℕ) :
    1024 * radius (q*N) (n+1) ≤ d*N := by
  simpa only [radius,mul_assoc] using Nat.mul_le_mul_right N h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
