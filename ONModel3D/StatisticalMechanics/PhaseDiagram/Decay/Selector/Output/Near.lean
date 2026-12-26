module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Shape
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum

/-! The two covariances have small total mass in a box of small
relative size. For the second charge the box sum uses the record at the inner
radius, and its amplitude uses the fixed dyadic ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (Setting)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k : ℕ}

theorem radius_split (hn : k ≤ n) :
    ((2 : ℝ) ^ n) ^ 2 * 2 ^ (n - k) = ((2 : ℝ) ^ n) ^ 3 / 2 ^ k := by
  rw [eq_div_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hn, pow_succ _ 2]

theorem second_sum (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν) (hu : Steady i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ n in atTop, ∑ x ∈ box (2 ^ (n - k)), second i j ν n x ≤
      C * (((2 : ℝ) ^ n) ^ 3 / 2 ^ k) := by
  obtain ⟨K, R₀, hr⟩ := hs.regular (5 / 4) (by norm_num)
  obtain ⟨B, hB, hb⟩ := Deficit.Source.double_record h hij (ρ := 5 / 4) (by norm_num) K
  obtain ⟨A, hA, ha⟩ := hs.amplitude
  refine ⟨2 * (A + 1) ^ 2 * B * 8 ^ 2, by positivity, fun k => ?_⟩
  filter_upwards [(amplitude_limit ha).eventually_le_const (lt_add_one A),
    Backward.Double.double_back h hij ⟨A, hA, ha⟩ hu k, eventually_ge_atTop (R₀ + k)]
    with n hn hd hn'
  have hr₀ : R₀ ≤ 2 ^ (n - k) := (by omega : R₀ ≤ n - k).trans Nat.lt_two_pow_self.le
  have h1 := hb _ Nat.one_le_two_pow (hr _ hr₀)
  push_cast at h1
  have hd₀ := Growth.double_pos h hij (2 ^ n)
  have hg : 0 ≤ amplitude i j ν n := mul_nonneg (by positivity) (Growth.axial_pos h hij _).le
  have h2 : (∑ x ∈ box (2 ^ (n - k)), charge i j 2 ν x) / double i j ν (2 ^ n) ^ 2 ≤
      B * (2 ^ (n - k) : ℝ) ^ 3 * (8 * 2 ^ k) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [mul_assoc _ (((8 : ℝ) * 2 ^ k) ^ 2) _, ← mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Growth.double_pos h hij _).le hd 2) (by positivity)) hB.le
  simp only [second_eq, ← mul_sum, ← sum_div]
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hn 2) two_pos.le) h2
    (div_nonneg (sum_nonneg fun x _ => Growth.charge_nonneg h hij _ x) (sq_nonneg _)) (by positivity)
  refine h3.trans_eq ?_
  rw [← radius_split (by omega : k ≤ n)]
  have e : (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e]
  ring

theorem single_sum (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n T : ℕ), 1 ≤ T →
      ∑ x ∈ box (3 * T), single i j ν n x ^ 2 ≤ C * (((2 : ℝ) ^ n) ^ 2 * T) := by
  obtain ⟨_, B, _, _, hp⟩ := Far.exists_profile hN h hij hq
  let L := 2 * B + 1
  have hB := hp.pos.2.1
  have hL : 0 < L := by unfold L; positivity
  have h1 (t : ℕ) : (1 + (t : ℝ)) * axial i j ν t ≤ L := by
    cases t with
    | zero =>
      have h0 : axial i j ν 0 ≤ 1 :=
        (le_abs_self _).trans (Growth.abs_charge_le_one hij h.stationary 1 _)
      unfold L
      push_cast
      linarith
    | succ t =>
      have h2 := hp.upper (t + 1) (by omega)
      rw [le_div_iff₀ (by positivity)] at h2
      push_cast at h2 ⊢
      have h3 := Growth.axial_pos h hij (t + 1)
      unfold L
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) h3.le]
  refine ⟨26 * 4 * L ^ 2, by positivity, fun n T hT => ?_⟩
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  simp only [single, mul_pow, ← mul_sum]
  have h2 : ∑ x ∈ box (3 * T), charge i j 1 ν x ^ 2 ≤
      ∑ x ∈ box (3 * T), axial i j ν (radius x) ^ 2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (Growth.charge_nonneg h hij 1 _)
      (Growth.charge_le_axis h hij one_ne_zero x) 2
  refine (mul_le_mul_of_nonneg_left (h2.trans (Far.box_radial
    (g := fun u => axial i j ν u ^ 2) (fun _ => sq_nonneg _) _)) (by positivity)).trans ?_
  have h3 : (∑ u ∈ range (3 * T + 1), (1 + (u : ℝ)) ^ 2 * axial i j ν u ^ 2) ≤
      4 * T * L ^ 2 := by
    refine (sum_le_card_nsmul _ _ (L ^ 2) fun u _ => ?_).trans ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Growth.axial_pos h hij _).le) (h1 u) _
    · rw [nsmul_eq_mul, card_range]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 26))
    (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
