module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parameters for the marked second moment in large-charge/encounter.md.
One factor of the charge mass is kept at the outer scale. The other
m - 1 factors absorb the two magnetic legs and the volume fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

/-- m is odd for the change of orientation. For the second moment
the near-pair term already has the required degree two. -/
structure ScaleChoice (ε : ℝ) (m L : ℕ) : Prop where
  positive : 0 < ε
  odd : Odd m
  three : 3 ≤ m
  two : 2 ≤ L
  spread : 9 ≤ ε / 2 * ((m - 1 : ℕ) : ℝ)
  gain : 108 * ((m : ℝ)^2 + 4)^2 ≤ (L : ℝ)^(ε/2)

variable {X Y : ℕ → ℝ} {ε C : ℝ} {m L R r : ℕ}

theorem exists_scale (hε : 0 < ε) : ∃ m L : ℕ, ScaleChoice ε m L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (9 / ε)
  let m := 2 * (n + 1) + 1
  let K := 108 * ((m : ℝ)^2 + 4)^2
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (K ^ (ε / 2)⁻¹))
  have hlarge := (le_max_left _ _).trans_lt hL
  have ht : 1 < L := by exact_mod_cast hlarge
  refine ⟨m, L, hε, ⟨n + 1, rfl⟩, by unfold m; omega, ht, ?_, ?_⟩
  · rw [show m - 1 = 2 * (n + 1) by rfl]
    push_cast
    linarith only [hε, (div_lt_iff₀ hε).mp hn]
  · have hK : 0 ≤ K := by unfold K; positivity
    have hk := Real.rpow_le_rpow (Real.rpow_nonneg hK _)
      ((le_max_right _ _).trans hL.le) (by positivity : 0 ≤ ε / 2)
    rwa [Real.rpow_inv_rpow hK (by positivity)] at hk

/-- Under the one-sided record condition, C Y_R bounds the envelope
U_R(ε). The recursion uses half the exponent in its normalization. -/
def volumeScale (Y : ℕ → ℝ) (ε C : ℝ) (R r : ℕ) : ℝ :=
  C * Y R * ((r : ℝ) / R) ^ (ε / 2)

theorem mass_le_volumeScale (hreg : Charge.Regular Y ε C R)
    (hr : 1 ≤ r) (hrR : r ≤ R) :
    Y r ≤ volumeScale Y ε C R r * ((r : ℝ) / R) ^ (ε / 2) := by
  have hp : 0 < (r : ℝ) / R := div_pos (by exact_mod_cast hr) (by exact_mod_cast hr.trans hrR)
  refine (hreg r hr hrR).trans_eq ?_
  rw [volumeScale, mul_assoc (C * Y R), ← Real.rpow_add hp, add_halves]
  ring

theorem volumeScale_bounds (hε : 0 < ε) (hC : 1 ≤ C) (hy : ∀ r, 1 ≤ Y r)
    (hreg : Charge.Regular Y ε C R) (hr : 1 ≤ r) (hrR : r ≤ R) :
    1 ≤ volumeScale Y ε C R r ∧ volumeScale Y ε C R r ≤ C * Y R := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast hr.trans hrR
  have hx : ((r : ℝ) / R) ^ (ε / 2) ≤ 1 := Real.rpow_le_one (by positivity)
    ((div_le_one hp).mpr (by exact_mod_cast hrR)) (by positivity)
  have hb := mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans (hy R))
  have hv : 0 ≤ volumeScale Y ε C R r := mul_nonneg hb (by positivity)
  exact ⟨(hy r).trans ((mass_le_volumeScale hreg hr hrR).trans (mul_le_of_le_one_right hv hx)),
    mul_le_of_le_one_right hb hx⟩

/-- Each level of the near-pair recurrence costs at most one half after
normalization. This identity of scales does not need an inner record. -/
theorem ScaleChoice.contract (hc : ScaleChoice ε m L) (hC : 1 ≤ C)
    (hy : ∀ r, 1 ≤ Y r) (l : ℕ) :
    54 * ((m : ℝ)^2 + 4)^2 * volumeScale Y ε C R l ≤
      volumeScale Y ε C R (L*l) / 2 := by
  have hv : 0 ≤ volumeScale Y ε C R l :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans (hy R))) (by positivity)
  have he : volumeScale Y ε C R (L*l) = (L : ℝ)^(ε/2) * volumeScale Y ε C R l := by
    rw [volumeScale, volumeScale, Nat.cast_mul, mul_div_assoc,
      Real.mul_rpow (by positivity) (by positivity), mul_left_comm]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc.gain hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
