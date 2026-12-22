module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Total
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conversion of the short and long retention estimates of
returnmark/step.md (2) and growth/long.md (1) to additive charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

variable {X M : ℕ → ℝ} {η c τ r : ℝ} {I V k₀ k J N : ℕ} {s : Segment} {L : List Segment}

theorem short_charge_of_ratio (hr : 0 < r) (h : r ≤ (2 : ℝ) ^ (-c)) :
    c ≤ -Real.logb 2 r := by
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hr).mpr h
  linarith only [hl]

/-- The square root in the long-segment bound contributes exactly half
of the observed logarithmic growth. -/
theorem long_charge_of_ratio (hX : ∀ n, 0 < X n) (hr : 0 < r) (hk : s.u + k = s.v)
    (h : r ≤ (2 : ℝ) ^ (τ * k) * Real.sqrt (X (2 ^ s.u) / X (2 ^ s.v))) :
    (dyadicLog X s.v - dyadicLog X s.u) / 2 - τ * ((s.v : ℝ) - s.u) ≤
      -Real.logb 2 r := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr h
  have hd := div_pos (hX (2 ^ s.u)) (hX (2 ^ s.v))
  rw [Real.logb_mul (by positivity) (Real.sqrt_pos.mpr hd).ne',
    Real.logb_rpow (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos hd, ← dyadicLog_sub hX] at hl
  have he : (s.v : ℝ) - s.u = k := by rw [← hk, Nat.cast_add, add_sub_cancel_left]
  rw [he]
  linarith only [hl]

/-- Both estimates refer to the masses of the same successive filters.
No claim of independence of the selected segments is required. -/
theorem MassBounds.of_ratio (hX : ∀ n, 0 < X n)
    (hL : Admissible (dyadicLog X) η k₀ k J N L)
    (hpos : ∀ i ≤ L.length, 0 < M i)
    (hdec : ∀ i < L.length, M (i + 1) ≤ M i)
    (hshort : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = false →
      M (i + 1) / M i ≤ (2 : ℝ) ^ (-c))
    (hlong : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = true →
      M (i + 1) / M i ≤ (2 : ℝ) ^ (τ * k) * Real.sqrt (X (2 ^ L[i].u) / X (2 ^ L[i].v))) :
    MassBounds (dyadicLog X) c τ I V L M := by
  refine ⟨hpos, hdec, ?_⟩
  intro i hi hI hV
  have hr := div_pos (hpos (i + 1) hi) (hpos i hi.le)
  have hs := hL.valid L[i] (List.getElem_mem hi)
  unfold Segment.cost
  split
  · rename_i hl
    rw [Segment.Valid, ite_eq_left hl] at hs
    exact long_charge_of_ratio (s := L[i]) hX hr hs.1 (hlong i hi hI hV hl)
  · rename_i hl
    exact short_charge_of_ratio hr (hshort i hi hI hV (by simpa using hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
