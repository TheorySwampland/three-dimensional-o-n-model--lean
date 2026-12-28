module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Bound

/-! Iterate the comparison with four magnetic legs before making a
change of magnetic unit. In the final incomplete dyadic interval one
uses antitonicity of the two original correlations separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos axial_antitone)

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest} {r R : ℕ}

/-- The four-leg cost after removing the guaranteed gain. -/
def four (ν : State) (n : ℕ) :=
  (n : ℝ) ^ (1/1000 : ℝ) * axial ν n ^ 2 / Unit.p ν n

theorem four_pos (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) : 0 < four ν r :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _)
    (sq_pos_of_pos (axial_pos hν _))) (Unit.p_pos hν _)

theorem Recovers.contract (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : ∀ᶠ n in atTop, four ν (2*n) ≤ four ν n := by
  filter_upwards [h.four_step hν hf] with n hn
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (sq_pos_of_pos (axial_pos hν _))
    (Unit.p_pos hν _)] at hn
  rw [four, four, div_le_div_iff₀ (Unit.p_pos hν _) (Unit.p_pos hν _), Nat.cast_mul,
    Nat.cast_two, Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  apply le_trans (b := (n : ℝ) ^ (1/1000 : ℝ) *
      (Unit.p ν (2*n) * axial ν n ^ 2))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn.le (by positivity))
    ring
  · exact le_of_eq (by ring)

theorem Recovers.between (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
      four ν m ≤ 2 ^ (11/4 : ℝ) * four ν n := by
  filter_upwards [h.doubling hν hf] with n hn m hm hm'
  have hp := hn.le.trans (Unit.p_antitone hν hm')
  have hg := pow_le_pow_left₀ (axial_pos hν m).le (axial_antitone hν hm) 2
  have hw := Real.rpow_le_rpow (Nat.cast_nonneg m)
    (show (m : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hm') (by norm_num : (0 : ℝ) ≤ 1/1000)
  rw [four, four, ← mul_div_assoc, div_le_div_iff₀ (Unit.p_pos hν _) (Unit.p_pos hν _)]
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul hw hg (sq_nonneg _) (by positivity))
    (Unit.p_pos hν n).le
  refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _),
    Real.rpow_sub zero_lt_two, div_eq_mul_inv]
  have ht := (Real.rpow_pos_of_pos zero_lt_two (11/4 : ℝ)).ne'
  field_simp

/-- Common interpolation for the ratios of a thermal unit to two or
four magnetic legs. The final interval need not be a complete step. -/
private theorem cost_tail {Y : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hd : ∀ᶠ n in atTop, Y (2*n) ≤ Y n)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n → Y m ≤ A * Y n) :
    ∀ᶠ n in atTop, ∀ m ≥ n, Y m ≤ A * Y n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and hb)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' m hm
  have hi (k : ℕ) : N ≤ 2^k * n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hit (k : ℕ) : Y (2^k * n) ≤ Y n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hN _ (hi k)).1.trans ih
  have hr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hr).mpr (Nat.cast_le.mpr hm))
    (one_lt_two (α := ℝ))
  have hl : 2^j*n ≤ m := by exact_mod_cast (le_div_iff₀ hr).mp hj
  have hu : m ≤ 2*(2^j*n) := by
    rw [← mul_assoc, ← pow_succ']
    exact_mod_cast ((div_lt_iff₀ hr).mp hj').le
  exact ((hN _ (hi j)).2 m hl hu).trans (mul_le_mul_of_nonneg_left (hit j) (by positivity))

private theorem cost_bound {Y : ℕ → ℝ} {A : ℝ}
    (hp : ∀ n, 0 < n → 0 < Y n) (h : ∀ᶠ n in atTop, ∀ m ≥ n, Y m ≤ A * Y n) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R → Y R ≤ C * Y r := by
  have ht : ∀ᶠ n in atTop, ∀ m ≥ n, Real.log (Y m) - Real.log (Y n) ≤
      Real.log A := by
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn' m hm
    rw [← Real.log_div (hp _ (hn'.trans_le hm)).ne' (hp _ hn').ne']
    exact Real.log_le_log (div_pos (hp _ (hn'.trans_le hm)) (hp _ hn'))
      ((div_le_iff₀ (hp _ hn')).mpr (hn m hm))
  obtain ⟨K,hK⟩ := Equator.Law.Log.extend_bound (F := fun n => Real.log (Y n)) ht
  refine ⟨Real.exp K,Real.exp_pos _,fun r R hr hR => ?_⟩
  rw [← div_le_iff₀ (hp _ hr), ← Real.log_le_log_iff
    (div_pos (hp _ (hr.trans_le hR)) (hp _ hr)) (Real.exp_pos _),
    Real.log_exp, Real.log_div (hp _ (hr.trans_le hR)).ne' (hp _ hr).ne']
  exact hK _ _ hR

theorem Recovers.four_tail (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ∀ m ≥ n, four ν m ≤ 2 ^ (11/4 : ℝ) * four ν n :=
  cost_tail (by positivity) (h.contract hν hf) (h.between hν hf)

theorem Recovers.four_bound (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R → four ν R ≤ C * four ν r :=
  cost_bound (fun _ hr => four_pos hν hr) (h.four_tail hν hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
