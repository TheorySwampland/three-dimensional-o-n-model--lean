module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Space.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Series.Compare

/-! Size of shell windows. An inner source of mass one costs a constant,
and pairing two shells costs the smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (two unit)
open Ratio (IsSource)
open Combine (IsShell)

variable {C H : ℝ} {n m : ℕ} {U W : Window}

/-- Uniform size and response bounds on a shell. -/
structure Shell (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (H : ℝ)
    (n : ℕ) (U : Window) : Prop where
  nonneg : 0 ≤ U
  support : U.support ⊆ box (2 ^ n)
  total : ∑ x ∈ U.support, U x ≤ H * 2 ^ n
  response : ∀ {p : Window} {r : ℕ}, IsSource p r → r ≤ 2 ^ n →
    0 ≤ two i j ν p U ∧ two i j ν p U ≤ H

theorem shells (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ U, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) U →
      Shell i j ν H n U := by
  obtain ⟨A, hA, hlim⟩ := Frame.amplitude hN h hij hq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually_const_le (half_lt_self hA))
  let L := |C| / (A / 2)
  have hL : 0 ≤ L := by positivity
  refine ⟨1 + 750000 * L, by linarith, n₀, fun n hn U hU => ?_⟩
  have hS := Combine.shell_support (m := 1) (Nat.two_pow_pos n) (by norm_num) hU
  rw [one_mul] at hS
  have hl : A / 2 ≤ 2 ^ n * axial i j ν (2 ^ n) := by
    have h1 := hn₀ (2 ^ n) (hn.trans Nat.lt_two_pow_self.le)
    push_cast at h1
    exact h1
  have hh (x : Site) : U x ≤ L / 4 ^ n := by
    have hp := Growth.axial_pos h hij (2 ^ n)
    refine (hU.height x).trans ?_
    rw [show L / 4 ^ n = |C| / ((A / 2) * 4 ^ n) by rw [← div_div]]
    push_cast
    refine div_le_div₀ (abs_nonneg _) (le_abs_self C) (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 4 ^ n)
    rw [show (4:ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h1 ⊢
    exact h1.trans_eq (by ring)
  refine ⟨hU.nonneg, hS, ?_, fun hp hr => ?_⟩
  · have hn' : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hcard : (#(box (2 ^ n)) : ℝ) ≤ 27 * 8 ^ n := by
      rw [Pressure.box_card]
      calc _ ≤ (((3 * 2 ^ n : ℕ) ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * 2 ^ n + 1 ≤ 3 * 2 ^ n) 3
        _ = _ := by
            push_cast
            rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
            norm_num
    calc _ ≤ ∑ _x ∈ box (2 ^ n), L / 4 ^ n :=
          (sum_le_sum fun x _ => hh x).trans
            (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity)
      _ ≤ 27 * 8 ^ n * (L / 4 ^ n) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 27 * L * 2 ^ n := by
          rw [show (8:ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨h1, h2⟩ := Settle.two_box h hij hp hr hU.nonneg hS hh
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)] at h2
    exact ⟨h1, by linarith⟩

theorem Shell.pair (hH : 1 ≤ H) (hU : Shell i j ν H m U) (hW : Shell i j ν H n W)
    (hmn : m ≤ n) : two i j ν U W ≤ H ^ 2 * 2 ^ m := by
  have he : two i j ν U W = ∑ x ∈ U.support, U x * two i j ν (unit x) W :=
    Backward.Double.two_window (i := i) (j := j) (ν := ν) _ _
  rw [he]
  calc _ ≤ ∑ x ∈ U.support, U x * H := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hU.nonneg x)
        have hx' : IsSource (unit x) (2 ^ m) := ⟨Duration.unit_nonneg _, by simp [unit],
          (Finsupp.support_single_subset.trans (singleton_subset_iff.mpr (hU.support hx)))⟩
        exact (hW.response hx' (Nat.pow_le_pow_right two_pos hmn)).2
    _ = (∑ x ∈ U.support, U x) * H := (sum_mul _ _ _).symm
    _ ≤ H * 2 ^ m * H := mul_le_mul_of_nonneg_right hU.total (by linarith)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
