module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! Propagation to fixed multiples of one record radius, as in
ratio/record.md and growth/outer.md. The constant can depend on the
chosen multiple and is uniform over all sufficiently large records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory
open Budget (dyadicLog IsRecord)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β]

/-- A midpoint inequality extends one lower estimate to any fixed
multiple, using only the upper estimate at half the initial radius. -/
theorem propagate_lower {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hm : Antitone g)
    (hmid : ∀ m n, g (m+n) ^ 2 ≤ g m * g (m+2*n))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (A : ℝ), 0 < A →
      g r ≤ b * A → a * A ≤ g (2*r) → c * A ≤ g (L*r) := by
  suffices ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (A : ℝ), 0 < A →
      g r ≤ b * A → a * A ≤ g (2*r) → c * A ≤ g ((k+2)*r) by
    obtain ⟨c,hc,h⟩ := this L
    exact ⟨c,hc,fun r A hA hu hl => (h r A hA hu hl).trans
      (hm (Nat.mul_le_mul_right r (by omega)))⟩
  intro k
  induction k with
  | zero => exact ⟨a,ha,fun _ _ _ _ hl => hl⟩
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨c^2 / b,by positivity,?_⟩
    intro r A hA hu hl
    have hx := (hm (Nat.le_mul_of_pos_left r (Nat.succ_pos k))).trans hu
    have hy := hmid ((k+1)*r) r
    rw [show (k+1)*r + r = (k+2)*r by ring,← Nat.add_mul] at hy
    apply le_of_mul_le_mul_left _ (mul_pos hb hA)
    calc
      b * A * (c^2 / b * A) = (c * A)^2 := by field_simp
      _ ≤ g ((k+2)*r)^2 := pow_le_pow_left₀ (by positivity) (h r A hA hu hl) 2
      _ ≤ _ := hy.trans (mul_le_mul_of_nonneg_right hx (hg _))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Uniform comparison at a fixed integer multiple of the outer radius. -/
theorem axial_lower_record (hν : IsFreeBoundaryState β ν) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 3 ≤ j → IsRecord (dyadicLog (boxSum ν)) (5 / 6) j →
      c * (boxSum ν (2^j) / (2 : ℝ)^(3*j)) ≤ axial ν (L * 2^j) := by
  have hC := pointDecayConstant_pos
  obtain ⟨c,hc,h⟩ := propagate_lower (axial_nonneg hν) (axial_antitone hν)
    (axial_logConvex hν) (a := 1 / 54) (b := pointDecayConstant * (8 : ℝ)^3)
    (by norm_num) (by positivity) (L * 8)
  refine ⟨c,hc,?_⟩
  intro j hj hr
  obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
  have hp : 0 < 2^k := by positivity
  have hu := axial_upper_of_le_mul hν (M := 8) hp
    (show 2^k ≤ 8 * 2^k by omega) le_rfl
  have hl := axial_lower_of_half hν (by positivity) (by omega) (boxSum_quarter_le_half hν hr)
  have hR : (2 : ℕ)^(k+3) = 8 * 2^k := by ring
  have he : (2 : ℝ)^(3*(k+3)) = (↑(8 * 2^k : ℕ) : ℝ)^3 := by
    rw [mul_comm,pow_mul,← hR,Nat.cast_pow,Nat.cast_two]
  rw [he,hR,← mul_assoc]
  have hpos := boxSum_pos hν (8 * 2^k)
  exact h (2^k) _ (by positivity) (by simpa only [Nat.cast_ofNat] using hu) hl

theorem axial_lower (hν : IsFreeBoundaryState β ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 3 ≤ j → IsRecord (dyadicLog (boxSum ν)) (5 / 6) j →
      c * (boxSum ν (2^j) / (2 : ℝ)^(3*j)) ≤ axial ν (2^j) := by
  simpa only [one_mul] using axial_lower_record hν 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
