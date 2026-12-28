module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison of two rates and vanishing of the exponential window at
fixed endpoints. The signal itself need not be continuous or measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Real Set
open scoped Topology

variable {b : ℝ → ℝ} {t₀ ν η B : ℝ}

private theorem dist_floor {s : ℝ} (hs : t₀ ≤ s) :
    |s - (⌊s⌋₊ : ℝ)| ≤ |t₀| + 1 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h))]
    linarith only [Nat.lt_floor_add_one s, abs_nonneg t₀]
  · rw [Nat.floor_of_nonpos h, Nat.cast_zero, sub_zero, abs_of_nonpos h]
    linarith only [hs, neg_le_abs t₀]

/-- The supremum can be estimated after squaring. Thus one geometric
factor suffices and no interpolation between the two rates is needed. -/
theorem summable_exponential (hν : 0 ≤ ν) (hη : 0 < η) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B)
    (hs : Summable (fun n : ℕ => exponential b t₀ ν n ^ 2)) :
    Summable (fun j : ℕ => exponential b t₀ η j ^ 2) := by
  let C := exp ((η + ν) * (|t₀| + 1))
  let f : ℕ → ℝ := fun n => exponential b t₀ ν n ^ 2
  have hf (n : ℕ) : 0 ≤ f n := sq_nonneg _
  obtain ⟨hr, ht⟩ := summable_weighted hη hf hs
  refine (ht.mul_left (C ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
  refine (Real.le_sqrt (exponential_nonneg hη.le hb hB _)
    (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ =>
      mul_nonneg (weight_pos _ _ _).le (hf _)))).mp ?_
  apply ciSup_le
  intro s
  let n := ⌊(s : ℝ)⌋₊
  have hd : |(s : ℝ) - n| ≤ |t₀| + 1 := dist_floor s.property
  have hbound : exp (-η * |(s : ℝ) - j|) * b s ≤
      C * weight η j n * exponential b t₀ ν n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_exponential hν hb hB n s.property)
      (mul_nonneg (exp_pos _).le (weight_pos _ _ _).le))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hb _ s.property)
    unfold C weight
    rw [← exp_add, ← exp_add, exp_le_exp]
    have hm := abs_sub_le (j : ℝ) (s : ℝ) n
    rw [abs_sub_comm (j : ℝ) (s : ℝ)] at hm
    linarith only [mul_le_mul_of_nonneg_left hm hη.le, mul_le_mul_of_nonneg_left hd hν,
      mul_le_mul_of_nonneg_left hd hη.le]
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (hb _ s.property)) hbound 2).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sq_le (weight_pos _ _ _).le (weight_le_one hη.le j n))
      (hf n)).trans ((hr j).le_tsum n (fun i _ => mul_nonneg (weight_pos _ _ _).le (hf i))))
    (sq_nonneg _)

/-- Vanishing along every bounded displacement controls the envelope
despite the supremum being taken over the whole half-line. -/
theorem tendsto_exponential (hν : 0 < ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) {t : ℕ → ℝ}
    (h : ∀ u : ℕ → ℝ, (∃ D : ℝ, ∀ i, |u i| ≤ D) →
      Tendsto (fun i => b (t i + u i)) atTop (𝓝 0)) :
    Tendsto (fun i => exponential b t₀ ν (t i)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall
    fun i => hc.trans_le (exponential_nonneg hν.le hb hB _), fun ε hε => ?_⟩
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hν)).mul_const B
  rw [zero_mul] at hl
  obtain ⟨D, hD, htail⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hnear (i : ℕ) : ∃ u : ℝ, |u| ≤ D ∧
      (b (t i + u) < ε / 2 → ∀ s : ℝ, |s - t i| ≤ D → b s < ε / 2) := by
    by_cases h' : ∀ s : ℝ, |s - t i| ≤ D → b s < ε / 2
    · exact ⟨0, by simpa using hD, fun _ => h'⟩
    push Not at h'
    obtain ⟨s, hs, hbs⟩ := h'
    exact ⟨s - t i, hs, fun hu => False.elim
      (hbs.not_gt (by simpa only [add_sub_cancel] using hu))⟩
  choose u hu hu' using hnear
  filter_upwards [(h u ⟨D, hu⟩).eventually (gt_mem_nhds (half_pos hε))] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ciSup_le
  intro s
  rcases le_total |(s : ℝ) - t i| D with hs | hs
  · exact (mul_le_of_le_one_left (hb _ s.property) (weight_le_one hν.le s (t i))).trans
      (hu' i hi s hs).le
  · refine le_trans ?_ (le_of_lt htail)
    apply mul_le_mul _ (hB _ s.property) (hb _ s.property) (exp_pos _).le
    rw [exp_le_exp, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hs hν.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
