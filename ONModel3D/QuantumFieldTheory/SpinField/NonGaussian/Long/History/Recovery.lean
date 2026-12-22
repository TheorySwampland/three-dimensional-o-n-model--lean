module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Span
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity

/-! The two limits in the recovery of the inner probes in growth/stop.md.
First apply the lattice estimate at finitely many fixed multipliers. The
number of selected intervals to look back can then be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History

open Budget Filter
open scoped ENNReal Topology

/-- At the earlier entrance j, the ancestor radius is at least 2^d
times the current radius. This is a one-sided condition. -/
def Room (L : List Segment) (i j d : ℕ) : Prop :=
  ∃ (hi : i < L.length) (hj : j < L.length), j < i ∧ 2 ^ d * 2 ^ L[i].v ≤ (2 : ℕ) ^ L[j].v

variable {x : ℕ → ℝ} {η a γ C ε : ℝ} {k₀ k J d₀ : ℕ}
  {ι : Type*} {F : Filter ι} {L : ι → List Segment}
  {i N : ι → ℕ} {M : ι → ℕ → ℝ≥0∞} {E : ι → ℝ≥0∞}

theorem absorb_reserve {P Q R : ℝ≥0∞} {d : ℕ} (hC : 0 ≤ C)
    (hprobe : R ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-γ * d)) * P)
    (hM : P ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * d)) * Q) :
    R ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((a - γ) * d)) * Q := by
  refine hprobe.trans ((mul_le_mul_right hM _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← Real.rpow_add (by norm_num), ← add_mul, add_comm (-γ), sub_eq_add_neg]

theorem small_after_reserve (h : a < γ) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C * (2 : ℝ) ^ ((a - γ) * d) < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (sub_neg.mpr h))).const_mul C
  rw [mul_zero] at ht
  simpa only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] using
    ht.eventually (gt_mem_nhds hε)

/-- If the unnormalized loss at complete multiplier 2^d is bounded by
C 2^(-γd) times the ancestor mass for each fixed d, it is negligible
relative to the incoming mass. The scale threshold may depend on d.
There is no assumption on the response of any individual exterior leg. -/
theorem recovery (hL : ∀ n, Admissible x η k₀ k J (N n) (L n))
    (hM : ∀ n (t : ℕ) (ht : t < (L n).length),
      ENNReal.ofReal ((2 : ℝ) ^ (-a * (((L n)[t].v : ℝ) - (L n)[t].u))) * M n t ≤ M n (t + 1))
    (h₀ : 0 < k₀) (hk : 0 < k) (hi : ∀ n, i n < (L n).length) (ht : Tendsto i F atTop)
    (h : a < γ) (hC : 0 ≤ C)
    (hprobe : ∀ d ≥ d₀, ∀ᶠ n in F, ∀ j, Room (L n) (i n) j d →
      E n ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-γ * d)) * M n j)
    (hε : 0 < ε) :
    ∀ᶠ n in F, E n ≤ ENNReal.ofReal ε * M n (i n) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop d₀).and (small_after_reserve h C hε)))
  have hp : 0 < m := (hm m le_rfl).1
  have hf : ∀ᶠ n in F, ∀ d ∈ Finset.Icc (m * min k₀ k) (m * max k₀ k),
      ∀ j, Room (L n) (i n) j d →
        E n ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-γ * d)) * M n j := by
    apply (eventually_all_finset _).mpr
    intro d hd
    have hmd := (Nat.le_mul_of_pos_right m (lt_min h₀ hk)).trans (Finset.mem_Icc.mp hd).1
    exact hprobe d (hm d hmd).2.1
  filter_upwards [ht.eventually (eventually_ge_atTop m), hf] with n hn hs
  obtain ⟨d, hd, hr, hb⟩ := lookback (hL n) (hM n) (hi n) hn
  have hroom : Room (L n) (i n) (i n - m) d := ⟨hi n, by have := hi n; omega, by omega, hr⟩
  have hmd := (Nat.le_mul_of_pos_right m (lt_min h₀ hk)).trans (Finset.mem_Icc.mp hd).1
  exact (absorb_reserve hC (hs d hd _ hroom) hb).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hm d hmd).2.2.le) _)

/-- Pass to the normalized experiment. The proof also applies to zero
mass, with the convention for real division used by Lean. -/
theorem tendsto_relative {P : ι → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, E n ≤ ENNReal.ofReal ε * P n) :
    Tendsto (fun n => (E n).toReal / (P n).toReal) F (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (by positivity), ?_⟩
  intro b hb
  filter_upwards [h _ (half_pos hb)] with n hn
  by_cases hp : (P n).toReal = 0
  · rw [hp, div_zero]
    exact hb
  have hne : P n ≠ ∞ := fun he => hp (by rw [he, ENNReal.toReal_top])
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hn
  rw [ENNReal.toReal_ofReal_mul _ _ (half_pos hb).le] at hle
  exact ((div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp))).mpr hle).trans_lt
    (half_lt_self hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History
end
