module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block

/-! If all sufficiently late blocks of one fixed length were sparse,
a partition into such blocks would bound every prefix up to a fixed
initial cost. Positive upper density therefore gives arbitrarily late
blocks with a common positive density at every length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open History Filter

private theorem sparse_prefix {E : Set ℕ} {γ : ℝ} (hγ : 0 < γ) {L N : ℕ} (hL : 0 < L)
    (hs : ∀ i ≥ N, (count E i (i+L) : ℝ) < γ * L) (m : ℕ) :
    (count E 0 m : ℝ) ≤ γ * m + ((N+L : ℕ) : ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : N + L ≤ m
    · let i := m - L
      have hi : i < m := by omega
      have he : i + L = m := by omega
      rw [← sum_count E (Nat.zero_le i) hi.le, Nat.cast_add]
      have hs' := hs i (by omega)
      rw [he] at hs'
      refine (add_le_add (ih i hi) hs'.le).trans_eq ?_
      rw [← he, Nat.cast_add i L]
      ring
    · have he : count E 0 m ≤ N + L := (count_le E 0 m).trans (by omega)
      exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_left (by positivity))

theorem blocks {E : Set ℕ} (h : Dense E) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, ∃ᶠ i : ℕ in atTop,
      γ * (↑(n+1 : ℕ) : ℝ) ≤ (count E i (i+(n+1)) : ℝ) := by
  obtain ⟨γ,hγ,hfreq⟩ := h
  refine ⟨γ/2, half_pos hγ, fun n => ?_⟩
  by_contra hbad
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hbad)
  have hlarge : ∀ᶠ m : ℕ in atTop, ((N+(n+1) : ℕ) : ℝ) / (γ/2) < m :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨m,hm,hgt⟩ := (hfreq.and_eventually hlarge).exists
  have hu := sparse_prefix (E := E) (N := N) (half_pos hγ) (Nat.succ_pos n)
    (fun i hi => lt_of_not_ge (hN i hi)) m
  linarith only [hu,hm,(div_lt_iff₀ (half_pos hγ)).mp hgt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
