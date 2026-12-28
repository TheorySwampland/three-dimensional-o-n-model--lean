module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Power
import Mathlib.Tactic

/-! Logarithmic pressure comparison from a single positive half-period test value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open FixedCenter.Large.Cylinder

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {r : ℕ}

variable {Z I : ℝ}

theorem value_lower (hZ : 0 < Z) (hK : Hermitian K) (f g : C(Y, ℝ))
    (hf : mass μ f = Z) (hg : mass μ g = Z)
    (hv : Real.exp ((Real.log Z - I)/2) ≤ value μ K f g / Z) (r : ℕ) :
    Real.exp (((r:ℝ)+1) * (Real.log Z - I)) ≤ square μ (power μ K r) := by
  have ht := value_power (μ := μ) hK f g r
  rw [hf, hg] at ht
  calc
    _ = (Real.exp ((Real.log Z - I)/2) ^ 2) ^ (r+1) := by
      rw [sq, ← Real.exp_add, ← Real.exp_natCast_mul]
      push_cast
      congr 1
      ring
    _ ≤ ((value μ K f g / Z) ^ 2) ^ (r+1) := by gcongr
    _ ≤ _ := by
      rw [div_pow, div_pow, sq Z, div_le_iff₀ (by positivity), mul_comm]
      exact ht

theorem log_comparison (hZ : 0 < Z) (hK : Hermitian K) (f g : C(Y, ℝ))
    (hf : mass μ f = Z) (hg : mass μ g = Z)
    (hv : Real.exp ((Real.log Z - I)/2) ≤ value μ K f g / Z)
    (hs : square μ K = Z) (hr : 0 < r) :
    |Real.log (square μ (power μ K (r-1))) - r * Real.log Z| ≤ (r:ℝ) * I := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, abs_sub_comm, abs_of_nonneg]
  · have h := value_lower hZ hK f g hf hg hv r
    have he := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at he
    push_cast
    linarith only [he]
  · have h := square_power μ K r
    rw [hs] at h
    have hp := (Real.exp_pos _).trans_le (value_lower hZ hK f g hf hg hv r)
    rw [sub_nonneg, ← Real.log_pow]
    exact Real.log_le_log hp h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
