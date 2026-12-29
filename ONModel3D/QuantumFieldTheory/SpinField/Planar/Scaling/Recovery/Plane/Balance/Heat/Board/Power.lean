module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Normalized eigenvalues give coefficients for the heat expansion.
Each positive power sum is controlled by a normalized integer heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Set UniqueCFT.Entropy.SSA

variable {J : Type*} [Fintype J] [DecidableEq J] {T : Matrix J J ℝ} {L : ℝ}

def coefficient (d : Resolution T) (L : ℝ) (g : ℕ) (i : J) : ℝ :=
  (d.val i / L) ^ g

theorem limits (d : Resolution T) (hL : 0 < L) (hd : ∀ i, d.val i ≤ L)
    (g : ℕ) (i : J) : coefficient d L g i ∈ Icc (0 : ℝ) 1 := by
  have h₀ := div_nonneg (d.nonneg i) hL.le
  have h₁ := (div_le_one hL).mpr (hd i)
  exact ⟨pow_nonneg h₀ _, pow_le_one₀ h₀ h₁⟩

theorem power (d : Resolution T) (hL : 0 < L) (hd : ∀ i, d.val i ≤ L)
    {g m : ℕ} {s : ℝ} (_hs : 0 < s) (hm : (m : ℝ) ≤ g * s) :
    (∑ i, (coefficient d L g i) ^ s) ≤ (T ^ m).trace / L ^ m := calc
  _ ≤ ∑ i, (d.val i / L) ^ m := by
    apply Finset.sum_le_sum
    intro i _
    have h₀ := div_nonneg (d.nonneg i) hL.le
    have h₁ := (div_le_one hL).mpr (hd i)
    rw [coefficient, ← Real.rpow_natCast_mul h₀, ← Real.rpow_natCast _ m]
    exact Real.rpow_le_rpow_of_exponent_ge' h₀ h₁ (Nat.cast_nonneg m) hm
  _ = _ := by simp only [div_pow, ← Finset.sum_div, trace_power d]

theorem power_exp (d : Resolution T) (hL : 0 < L) (hd : ∀ i, d.val i ≤ L)
    {g m : ℕ} {s ε r : ℝ} (hs : 0 < s) (hm : (m : ℝ) ≤ g * s)
    (htrace : 0 < (T ^ m).trace)
    (hlog : Real.log (T ^ m).trace - m * Real.log L ≤ ε * r) :
    (∑ i, (coefficient d L g i) ^ s) ≤ Real.exp (ε * r) := by
  refine (power d hL hd hs hm).trans ?_
  have hlog' : Real.log ((T ^ m).trace / L ^ m) ≤ ε * r := by
    rwa [Real.log_div htrace.ne' (pow_ne_zero _ hL.ne'), Real.log_pow]
  rw [← Real.exp_log (div_pos htrace (pow_pos hL m))]
  exact Real.exp_le_exp.mpr hlog'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
