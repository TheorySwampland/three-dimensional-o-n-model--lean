module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Scale

/-!
# The average of the high values has a small sixth moment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

variable {d : ℕ} {C M q : ℝ}

/-- The threshold is the square of the number of cells, in units of
the upper bound for the local sixth-moment root. -/
def level (d : ℕ) (M : ℝ) : ℝ := count d ^ 2 * M

theorem level_pos (d : ℕ) (hM : 0 < M) : 0 < level d M :=
  mul_pos (pow_pos (count_pos d) _) hM

def quota (d : ℕ) (q M : ℝ) : ℝ := M / (4 * (width d : ℝ)^q)

theorem quota_pos (d : ℕ) (q : ℝ) (hM : 0 < M) : 0 < quota d q M := by
  have hw : 0 < width d := lt_of_lt_of_le (by decide) (width_ge d)
  unfold quota
  positivity

private theorem arithmetic {N D : ℝ} (hN : 1 ≤ N) (hD : 0 < D) (hM : 0 < M)
    (hS : D^6 * (C + C^2) ≤ N^5) :
    N⁻¹ ^ 6 * (N * (C * M^6) + (N^6 / (N^2 * M)^6) * (N^2 * (C^2 * (M^6)^2))) ≤
      (M / D)^6 := by
  have hn := zero_lt_one.trans_le hN
  calc
    _ = (C / N^5 + C^2 / N^10) * M^6 := by field_simp
    _ ≤ (C / N^5 + C^2 / N^5) * M^6 := by
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_right₀ hN (by decide))
    _ ≤ (1 / D^6) * M^6 := by
      rw [← add_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact hS
    _ = (M / D)^6 := by rw [div_pow]; ring

theorem sparse_moment (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : Price r C) (hr : 0 < r) (hX : Test r X P) (hM : 0 < M) (hm : moment r X ≤ M^6)
    (hs : Small q C d) :
    moment (width d*r) (sparse d r (tail (level d M) X)) ≤ quota d q M ^ 6 := by
  let μ := freeCube (2*(width d*r))
  let L := level d M
  have hL : 0 < L := level_pos d hM
  have hi := ((hX.high L).sparse hν d).bounded
  have h₁ := hX.singles d μ
  have h₂ := hX.doubles d μ
  have h := integral_mono ((bounded_pow hi 6).integrable μ)
    ((h₁.add (h₂.const_mul ((count d)^6 / L^6))).const_mul ((count d)⁻¹ ^ 6))
    (sparse_point d r X hL)
  erw [integral_const_mul, integral_add h₁ (h₂.const_mul _), integral_const_mul] at h
  have hw : 0 < width d := lt_of_lt_of_le (by decide) (width_ge d)
  refine h.trans (le_trans ?_ (arithmetic (count_one d) (by positivity :
    0 < 4 * (width d : ℝ)^q) hM hs))
  exact mul_le_mul_of_nonneg_left (add_le_add (singles_le hC hc hr hX hm d)
    (mul_le_mul_of_nonneg_left (doubles_le hC hc hr hX hm d) (by positivity))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
