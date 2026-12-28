module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer

/-! Only the terminal index enters the tolerance for a near-record
suffix. If the logarithmic comparison costs are bounded, one fixed
length suffices for every suffix. Short suffixes cost a constant by
monotonicity of the lattice susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open NonGaussian Threshold Budget
open IntegerCharge.Growth.History (State mass)

variable {ν : State} {a : ℕ → ℝ} {p δ B D : ℝ}

/-- Transfer the suffix estimate of aperture/record to all pairs of
radii, allowing a bounded range of costs instead of a prescribed origin. -/
theorem lower_of_suffix (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hδ : 0 < δ)
    (ha : ∀ i n : ℕ, i ≤ n → a i - a n ≤ B)
    (hs : ∀ n N : ℕ, 1 ≤ N → N ≤ n →
      (∀ k ≤ n, a k - a n ≤ δ * ((n : ℝ) - k + N)) →
      p * N - D ≤ mass ν n - mass ν (n-N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, Charge.Regular (boxSum ν) p C R := by
  obtain ⟨L,hL⟩ := exists_nat_gt (B/δ)
  apply lower_of_dyadic hν hp (D := max D (p * (L+1)))
  intro i j hij
  rw [← Nat.cast_sub hij]
  by_cases h : L + 1 ≤ j-i
  · have h₁ : B ≤ δ * ((j-i : ℕ) : ℝ) :=
      (div_lt_iff₀' hδ).mp (hL.trans_le (Nat.cast_le.mpr (by omega))) |>.le
    have h₂ := hs j (j-i) (by omega) (Nat.sub_le ..) (fun k hk =>
      (ha k j hk).trans (h₁.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr hk))) hδ.le)))
    rw [Nat.sub_sub_self hij] at h₂
    exact (sub_le_sub_left (le_max_left ..) _).trans h₂
  · have hm : mass ν i ≤ mass ν j :=
      dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν) hij
    have ht : ((j-i : ℕ) : ℝ) ≤ L+1 := by exact_mod_cast (le_of_not_ge h)
    exact (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left ht hp).trans (le_max_right ..))).trans
      (sub_nonneg.mpr hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
