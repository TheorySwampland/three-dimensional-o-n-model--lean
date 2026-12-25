module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Paid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late

/-! Two equal labels near the origin against two far Laplace windows depend on their site only
through the relative distance, in the units of the second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window windowed two unit slot slot_apply)
open Ratio (wave bump relative relative_pos cross abs_wave_le)
open Ratio.Trace (slide slide_apply)
open Growth (triple envelope)
open Combine (windowed_slide slide_unit)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem slot_expand (P M : Multiset Window) (f : Window) :
    windowed i j ν P (f ::ₘ M) = f.sum fun y c => c * windowed i j ν P (unit y ::ₘ M) := by
  rw [← slot_apply]
  nth_rewrite 1 [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : Finsupp.single y (f y) = f y • unit y := by simp [unit]
  rw [h, map_smul, slot_apply, smul_eq_mul]

theorem pair_bound (P : Multiset Window) {S : Finset Site} {f g : Window} {a b T : ℝ}
    (hf : f.support ⊆ S) (hg : g.support ⊆ S) (ha : ∀ y, |f y| ≤ a) (hb : ∀ y, |g y| ≤ b)
    (hT : ∀ y ∈ S, ∀ y' ∈ S, |windowed i j ν P {unit y, unit y'}| ≤ T) :
    |windowed i j ν P {f, g}| ≤ (#S * a) * (#S * b) * T := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have h1 (y : Site) (hy : y ∈ S) : |windowed i j ν P (unit y ::ₘ {g})| ≤ #S * (b * T) := by
    rw [show unit y ::ₘ {g} = g ::ₘ {unit y} from Multiset.pair_comm _ _, slot_expand, Finsupp.sum_of_support_subset _ hg _ (by simp)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y' hy' => ?_
    rw [abs_mul]
    exact mul_le_mul (hb y') (hT y' hy' y hy) (abs_nonneg _) hb0
  change |windowed i j ν P (f ::ₘ {g})| ≤ _
  rw [slot_expand, Finsupp.sum_of_support_subset _ hf _ (by simp)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∑ y ∈ S, |f y * windowed i j ν P (unit y ::ₘ {g})| ≤ #S • (a * (#S * (b * T))) :=
    sum_le_card_nsmul _ _ _ fun y hy => by
      rw [abs_mul]
      exact mul_le_mul (ha y) (h1 y hy) (abs_nonneg _) ha0
  refine h2.trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

/-- The triple table at one far scale has the size of the second charge. -/
theorem triple_far_le (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y y' : Site,
      2 ^ n ≤ 4 * radius y → radius y ≤ 2 ^ (n + 3) → 2 ^ n ≤ 4 * radius y' →
        radius y' ≤ 2 ^ (n + 3) → |triple i j ν 0 y y'| ≤ K * relative i j ν n / 4 ^ n := by
  obtain ⟨A, B, C, R₀, p⟩ := exists_profile hN h hij hq
  obtain ⟨-, hB, hC⟩ := p.pos
  obtain ⟨D, hD, ht⟩ := Leg.triple_pair h hij (by norm_num : (0:ℝ) ≤ 5 / 4)
  refine ⟨D * (1024 * C * (√2 * B)) * (4 * B), by positivity, R₀, fun n hn y y' h1 h2 h3 h4 => ?_⟩
  have hn2 : (0:ℝ) < 2 ^ n := by positivity
  have hr {y : Site} (h1 : 2 ^ n ≤ 4 * radius y) : 1 ≤ radius y := by
    have := Nat.one_le_two_pow (n := n); omega
  have hax {y : Site} (h1 : 2 ^ n ≤ 4 * radius y) : axial i j ν (radius y) ≤ 4 * B / 2 ^ n := by
    refine (p.upper _ (hr h1)).trans ?_
    have h5 : (2:ℝ) ^ n ≤ 4 * radius y := by exact_mod_cast h1
    have h6 : (0:ℝ) < radius y := by exact_mod_cast hr h1
    rw [div_le_div_iff₀ h6 hn2]
    nlinarith
  have henv {r : ℕ} (h1 : 2 ^ n ≤ 4 * r) (h2 : r ≤ 2 ^ (n + 3)) :
      envelope i j ν (5 / 4) r ≤ 1024 * C * double i j ν (2 ^ n) := by
    have hr1 : 1 ≤ r := by have := Nat.one_le_two_pow (n := n); omega
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
    have h5 := Growth.envelope_scale (i := i) (j := j) (ν := ν) (ρ := 5 / 4) hr1 h2
    have h6 : (((2 ^ (n + 3) : ℕ) : ℝ) / r) ^ (5 / 4 : ℝ) ≤ 1024 := by
      have h7 : ((2 ^ (n + 3) : ℕ) : ℝ) / r ≤ 32 := by
        rw [div_le_iff₀ hr0]
        have : (2:ℝ) ^ n ≤ 4 * r := by exact_mod_cast h1
        push_cast; rw [pow_add]; linarith
      have h8 : 1 ≤ ((2 ^ (n + 3) : ℕ) : ℝ) / r := by
        rw [le_div_iff₀ hr0, one_mul]; exact_mod_cast h2
      calc _ ≤ (((2 ^ (n + 3) : ℕ) : ℝ) / r) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h8 (by norm_num)
        _ = (((2 ^ (n + 3) : ℕ) : ℝ) / r) ^ 2 := Real.rpow_two _
        _ ≤ 32 ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
        _ = _ := by norm_num
    have h9 := (p.record (2 ^ (n + 3)) (hn.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right two_pos (by omega))))).2
    have h10 : double i j ν (2 ^ (n + 3)) ≤ double i j ν (2 ^ n) :=
      Current.double_antitone h hij (Nat.pow_le_pow_right two_pos (by omega))
    have h11 : 0 ≤ double i j ν (2 ^ n) := Real.sqrt_nonneg _
    calc _ ≤ 1024 * (C * double i j ν (2 ^ (n + 3))) := h5.trans (mul_le_mul h6 h9
          ((Growth.profile h hij).envelope_pos Nat.one_le_two_pow).le (by norm_num))
      _ ≤ 1024 * (C * double i j ν (2 ^ n)) := by gcongr
      _ = _ := by ring
  have h5 := ht 0 y y' (by simpa using hr h1) (by simpa using hr h3)
  rw [sub_zero, sub_zero] at h5
  have hu := (relative_pos h hij n).le
  have h6 : double i j ν (2 ^ n) ≤ √2 * B * relative i j ν n / 2 ^ n := by
    rw [double_relative h hij]
    have := p.upper (2 ^ n) Nat.one_le_two_pow
    calc _ ≤ √2 * (B / ((2 ^ n : ℕ) : ℝ)) * relative i j ν n := by gcongr
      _ = _ := by push_cast; ring
  have h7 : √(axial i j ν (radius y)) * √(axial i j ν (radius y')) ≤ 4 * B / 2 ^ n := by
    rw [← Real.mul_self_sqrt (by positivity : 0 ≤ 4 * B / 2 ^ n)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hax h1)) (Real.sqrt_le_sqrt (hax h3)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  rw [abs_of_nonneg ((Growth.profile h hij).triple_nonneg 0 y y')]
  have h8 := (henv (r := min (radius y) (radius y')) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left h6 (by positivity))
  refine h5.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h8 hD.le) h7 (by positivity)
    (by positivity)).trans (le_of_eq ?_))
  rw [show (4:ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
