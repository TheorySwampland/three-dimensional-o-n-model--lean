module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Input
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.PartialSups
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The mass comparison of xy/endpoint.md (5). The running maximum of the
sequence tilted by one half increases only at records, and every late record
costs a fixed loss. The quadratic mass bound then gives a power below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter Finset QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- A sequence bounded from some index on is bounded. -/
theorem bound_of_eventually {f : ℕ → ℝ} (h : ∃ K : ℝ, ∀ᶠ n in atTop, f n ≤ K) :
    ∃ K : ℝ, ∀ n, f n ≤ K := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := (isBoundedUnder_of_eventually_le hK).bddAbove_range
  exact ⟨L, fun n => hL ⟨n, rfl⟩⟩

/-- An eventually decreasing sequence is bounded above. -/
theorem bound_of_step {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f (n + 1) ≤ f n) :
    ∃ K : ℝ, ∀ n, f n ≤ K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact bound_of_eventually ⟨f N, eventually_atTop.mpr ⟨N, fun n hn =>
    Nat.le_induction le_rfl (fun m hm hi => (hN m hm).trans hi) n hn⟩⟩

/-- The running maximum of the sequence tilted by the slope `p`. -/
def peak (y : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ := partialSups (fun i => y i - p * i) n

variable {x D e y : ℕ → ℝ} {p C : ℝ} {i n : ℕ}

theorem le_peak (y : ℕ → ℝ) (p : ℝ) (h : i ≤ n) : y i - p * i ≤ peak y p n :=
  le_partialSups_of_le (fun i : ℕ => y i - p * i) h

/-- The running maximum changes only at a record. -/
theorem peak_succ (y : ℕ → ℝ) (p : ℝ) (n : ℕ) : peak y p (n + 1) = peak y p n ∨
    IsRecord y p (n + 1) ∧ peak y p (n + 1) = y (n + 1) - p * ((n + 1 : ℕ) : ℝ) := by
  have hs : peak y p (n + 1) = peak y p n ⊔ (y (n + 1) - p * ((n + 1 : ℕ) : ℝ)) :=
    partialSups_succ (fun i : ℕ => y i - p * i) n
  rcases le_total (y (n + 1) - p * ((n + 1 : ℕ) : ℝ)) (peak y p n) with h | h
  · exact .inl (hs.trans (sup_eq_left.mpr h))
  · have he := hs.trans (sup_eq_right.mpr h)
    exact .inr ⟨fun i hi => (le_peak y p hi).trans he.le, he⟩

theorem peak_step (hp : 0 ≤ p) (hC : 0 ≤ C) (hy : ∀ j, y (j + 1) ≤ y j + C) (n : ℕ) :
    peak y p (n + 1) ≤ peak y p n + C := by
  rcases peak_succ y p n with h | ⟨_, h⟩
  · linarith only [h, hC]
  · rw [Nat.cast_succ] at h
    linarith only [h, hy n, le_peak y p (le_refl n), hp]

theorem peak_sub (hp : 0 ≤ p) (hC : 0 ≤ C) (hy : ∀ j, y (j + 1) ≤ y j + C)
    (h : i ≤ n) : peak y p n ≤ peak y p i + C * ((n : ℝ) - i) := by
  induction n, h using Nat.le_induction with
  | base => rw [sub_self, mul_zero, add_zero]
  | succ n _ hi =>
    rw [Nat.cast_succ]
    linarith only [hi, peak_step hp hC hy n]

/-- A small multiple of the running maximum is paid by the loss. -/
theorem IsLoss.peak_le (h : IsLoss x D e) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hy : ∀ j, y (j + 1) ≤ y j + C)
    (hr : ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ j in atTop, IsRecord y p j → ζ ≤ e j) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 ≤ a → a * C ≤ r → ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, ∀ n : ℕ, a * peak y p n ≤ D n + ε * n + K := by
  obtain ⟨ζ, hζ, hr⟩ := hr
  obtain ⟨r, hr0, hg⟩ := h.gain ζ hζ
  refine ⟨r, hr0, fun a ha hac ε hε => ?_⟩
  obtain ⟨K, hK⟩ := bound_of_step (f := fun n : ℕ => a * peak y p n - D (n + 1) - ε * n) (by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hr,
      (tendsto_add_atTop_nat 1).eventually hg,
      (tendsto_add_atTop_nat 1).eventually (h.drift ε hε)] with n h₁ h₂ h₃
    rw [Nat.cast_succ]
    rcases peak_succ y p n with hs | ⟨hs, _⟩
    · rw [hs]
      linarith only [h₃]
    · linarith only [h₂ (h₁ hs), mul_le_mul_of_nonneg_left (peak_step hp hC hy n) ha,
        hac, hε])
  refine ⟨max (a * peak y p 0 - D 0) (K + a * C), fun n => ?_⟩
  cases n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    linarith only [le_max_left (a * peak y p 0 - D 0) (K + a * C)]
  | succ n =>
    rw [Nat.cast_succ]
    linarith only [hK n, mul_le_mul_of_nonneg_left (peak_step hp hC hy n) ha, hε,
      le_max_right (a * peak y p 0 - D 0) (K + a * C)]

/-- A geometric sum of half powers is comparable with its last term. -/
theorem sum_half_le (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 : ℝ) ^ ((i : ℝ) / 2) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have hq : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  induction n with
  | zero => norm_num
  | succ n hi =>
    have he : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) * 2 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add two_pos, Nat.cast_succ, add_div]
    rw [sum_range_succ, he]
    have hz : (0 : ℝ) < 2 ^ ((n : ℝ) / 2) := by positivity
    linarith only [hi, mul_le_mul_of_nonneg_left hq hz.le]

/-- The quadratic mass bound at a fixed small rate. -/
theorem IsLoss.mass_le (h : IsLoss x D e) {a ε K : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hac : a * C ≤ 1 / 4) (hy : ∀ j, y (j + 1) ≤ y j + C)
    (hp : ∀ n : ℕ, a * peak y (1/2) n ≤ D n + ε * n + K)
    (hq : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (2:ℝ) ^ (y n) ≤ C * ∑ i ∈ range (n + 1), (2:ℝ) ^ (2 * x i - 3 * i)) :
    ∃ L : ℝ, ∀ n : ℕ, y n ≤ (1 + 2 * ε) * n - 2 * a * peak y (1/2) n + L := by
  obtain ⟨A, hA⟩ := h.close
  obtain ⟨Q, hQ, hq⟩ := hq
  refine ⟨2 * K + 2 * A + Real.logb 2 (Q * 4), fun n => ?_⟩
  set z : ℝ := (1 / 2 + 2 * ε) * n - 2 * a * peak y (1/2) n + 2 * K + 2 * A with hz
  have ht : ∀ i ∈ range (n + 1),
      (2:ℝ) ^ (2 * x i - 3 * i) ≤ 2 ^ z * (2:ℝ) ^ ((i : ℝ) / 2) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hd : (0 : ℝ) ≤ (n : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hin)
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h₁ := mul_le_mul_of_nonneg_left (peak_sub (p := 1/2) (by norm_num) hC hy hin) ha
    linarith only [hz, h₁, hp i, (abs_le.mp (hA i)).2, mul_nonneg hε hd,
      mul_le_mul_of_nonneg_right hac hd]
  have hs : (2:ℝ) ^ (y n) ≤
      2 ^ ((1 + 2 * ε) * n - 2 * a * peak y (1/2) n + (2 * K + 2 * A + Real.logb 2 (Q * 4))) := by
    have he : (1 + 2 * ε) * n - 2 * a * peak y (1/2) n + (2 * K + 2 * A + Real.logb 2 (Q * 4)) =
        Real.logb 2 (Q * 4) + (z + (n : ℝ) / 2) := by
      rw [hz]
      ring
    rw [he, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
      Real.rpow_add two_pos]
    calc
      _ ≤ Q * ∑ i ∈ range (n + 1), (2:ℝ) ^ z * (2:ℝ) ^ ((i : ℝ) / 2) :=
        (hq n).trans (mul_le_mul_of_nonneg_left (sum_le_sum ht) hQ.le)
      _ ≤ Q * (2 ^ z * (4 * (2:ℝ) ^ ((n : ℝ) / 2))) := by
        rw [← mul_sum]
        gcongr
        exact sum_half_le n
      _ = _ := by ring
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hs

/-- The mass grows with a power strictly below one. -/
theorem IsLoss.mass_power (h : IsLoss x D e)
    (hr : ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ j in atTop, IsRecord y (1/2) j → ζ ≤ e j)
    (hy : ∃ C : ℝ, ∀ j, y (j+1) ≤ y j + C)
    (hq : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (2:ℝ)^(y n) ≤ C * ∑ i ∈ Finset.range (n+1), (2:ℝ)^(2 * x i - 3 * i)) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, ∀ n : ℕ, y n ≤ (1-τ) * n + C := by
  obtain ⟨C, hC, hy⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, y (j+1) ≤ y j + C :=
    hy.imp' (fun C => |C|) fun C hC => ⟨abs_nonneg C, fun j =>
      (hC j).trans (add_le_add_right (le_abs_self C) _)⟩
  obtain ⟨r, hr0, hr⟩ := h.peak_le (by norm_num) hC hy hr
  obtain ⟨a, ha, har, haq⟩ : ∃ a : ℝ, 0 < a ∧ a * C ≤ r ∧ a * C ≤ 1 / 4 := by
    have hm : 0 < min r (1 / 4) := lt_min hr0 (by norm_num)
    have hb : min r (1 / 4) / (C + 1) * C ≤ min r (1 / 4) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hC])]
      exact mul_le_mul_of_nonneg_left (by linarith only) hm.le
    exact ⟨_, div_pos hm (by linarith only [hC]), hb.trans (min_le_left _ _),
      hb.trans (min_le_right _ _)⟩
  obtain ⟨K, hK⟩ := hr a ha.le har (a / 4) (by linarith only [ha])
  obtain ⟨L, hL⟩ := h.mass_le hC ha.le (by linarith only [ha]) haq hy hK hq
  have hu : ∀ n : ℕ, (1 + 2 * a) * peak y (1/2) n ≤
      (1 / 2 + a / 2) * n + |L| + |(1 + 2 * a) * y 0| := by
    intro n
    induction n with
    | zero =>
      have h0 : peak y (1/2) 0 = y 0 := by
        simp only [peak, partialSups_zero, Nat.cast_zero, mul_zero, sub_zero]
      rw [h0, Nat.cast_zero]
      linarith only [abs_nonneg L, le_abs_self ((1 + 2 * a) * y 0)]
    | succ n hi =>
      rcases peak_succ y (1/2) n with hs | ⟨_, hs⟩
      · rw [hs, Nat.cast_succ]
        linarith only [hi, ha]
      · linarith only [hs, hL (n + 1), le_abs_self L, abs_nonneg ((1 + 2 * a) * y 0)]
  have hb : 0 < 1 + 2 * a := by linarith only [ha]
  refine ⟨a / (2 * (1 + 2 * a)), by positivity,
    (|L| + |(1 + 2 * a) * y 0|) / (1 + 2 * a), fun n => ?_⟩
  have he : (1 - a / (2 * (1 + 2 * a))) * n + (|L| + |(1 + 2 * a) * y 0|) / (1 + 2 * a) =
      1 / 2 * n + ((1 / 2 + a / 2) * n + |L| + |(1 + 2 * a) * y 0|) / (1 + 2 * a) := by
    field_simp
    ring
  rw [he]
  linarith only [le_peak y (1/2) (le_refl n), (le_div_iff₀' hb).mpr (hu n)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
