module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Peak

/-! The outer window has fixed width in units of the selected mesh.
`D i t k` is the prediction norm at radius `2^k` when the window width
is `2^t`. All measurements use one sequence of terminal levels `J i`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter
open scoped Topology

/-- Control from the first exterior radius `s` through the observation level `k`.
The initial bound is relative to `s`, even if the window varies. -/
structure History (d : ℕ → ℝ) (s k : ℕ) (B c C : ℝ) : Prop where
  start : c ≤ B^(k-s) * d k
  compare : ∀ l, s ≤ l → l ≤ k → d l ≤ C * B^(k-l) * d k

/-- A fixed width for all sufficiently late rows of the same array. -/
structure Reference (d : ℕ → ℕ → ℝ) (J : ℕ → ℕ) (s : ℕ) (B c C : ℝ) : Prop where
  one_lt : 1 < B
  pos : 0 < c
  cost : 0 < C
  controlled : ∀ᶠ i in atTop, ∀ k, s ≤ k → k ≤ J i → History (d i) s k B c C

variable {D : ℕ → ℕ → ℕ → ℝ} {d : ℕ → ℕ → ℝ} {J i t k : ℕ → ℕ} {s : ℕ} {B c C : ℝ}

theorem Reference.bounds (h : Reference d J s B c C) :
    ∀ᶠ i in atTop, ∀ k, s ≤ k → k ≤ J i →
      c ≤ B^k * d i k ∧ ∀ l, s ≤ l → l ≤ k → d i l ≤ C * B^(k-l) * d i k := by
  filter_upwards [h.controlled] with i hi k hk hk'
  have hc := hi k hk hk'
  have hd := pos_of_mul_pos_right (h.pos.trans_le hc.start)
    (pow_nonneg (zero_le_one.trans h.one_lt.le) _)
  exact ⟨hc.start.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one_lt.le (Nat.sub_le ..)) hd.le),hc.compare⟩

/-- Both signs of the shift refer to one subsequence, one limiting field
and one geometric base, the power of two associated to its first dimension. -/
def Ratios (d : ℕ → ℕ → ℝ) (k : ℕ → ℕ) (b : ℝ) : Prop :=
  (∀ m : ℕ, Tendsto (fun i => d i (k i-m) / d i (k i)) atTop (𝓝 (b^m))) ∧
  ∀ m : ℕ, Tendsto (fun i => d i (k i+m) / d i (k i)) atTop (𝓝 ((b^m)⁻¹))

/-- Fixed-field input at a scale with a controlled history. No hypothesis
on the limit of the field at the initial scale is imposed. -/
def RatioLaw (D : ℕ → ℕ → ℕ → ℝ) (J : ℕ → ℕ) (B : ℝ) : Prop :=
  ∀ (i t k : ℕ → ℕ), Tendsto i atTop atTop → Tendsto (fun a => k a - t a) atTop atTop →
    ∀ c C : ℝ, 0 < c → 0 < C → (∀ᶠ a in atTop, t a + 1 ≤ k a ∧ k a ≤ J (i a) ∧
      History (D (i a) (t a)) (t a+1) (k a) B c C) →
    ∃ (v : ℕ → ℕ) (b : ℝ), StrictMono v ∧ 0 < b ∧ b < B ∧
      Ratios (fun a => D (i (v a)) (t (v a))) (k ∘ v) b

theorem Reference.ratios {t : ℕ} (h : Reference (fun i => D i t) J (t+1) B c C)
    (hr : RatioLaw D J B) (hi : Tendsto i atTop atTop) (hk : Tendsto k atTop atTop)
    (hj : ∀ᶠ a in atTop, k a ≤ J (i a)) :
    ∃ (v : ℕ → ℕ) (b : ℝ), StrictMono v ∧ 0 < b ∧ b < B ∧
      Ratios (fun a => D (i (v a)) t) (k ∘ v) b := by
  refine hr i (fun _ => t) k hi ?_ c C h.pos h.cost ?_
  · refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (t+l))] with a ha
    omega
  filter_upwards [hi.eventually h.controlled,hk.eventually (eventually_ge_atTop (t+1)),hj]
    with a ha ha' hJ
  exact ⟨ha',hJ,ha _ ha' hJ⟩

/-- The uniform positive overlap in a fixed conformal window permits
an arbitrarily large target height, chosen before the width is fixed. -/
def Launch (D : ℕ → ℕ → ℕ → ℝ) (J : ℕ → ℕ) (B : ℝ) : Prop :=
  ∀ M : ℝ, ∃ h N : ℕ, ∀ i ≥ N, ∀ t ≥ N, t + 1 + h ≤ J i →
    M ≤ B^h * D i t (t+1+h)

theorem launch_of_lower {b : ℝ} (hb : 0 < b) (hB : b < B) (hc : 0 < c)
    (hl : ∀ h : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ t ≥ N, t + 1 + h ≤ J i →
      c ≤ b^h * D i t (t+1+h)) : Launch D J B := by
  intro M
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).mpr hB)
  obtain ⟨h,hh⟩ := (ht.eventually (eventually_ge_atTop (M/c))).exists
  obtain ⟨N,hN⟩ := hl h
  refine ⟨h,N,fun i hi t hT hj => ?_⟩
  refine ((div_le_iff₀ hc).mp hh).trans
    ((mul_le_mul_of_nonneg_left (hN i hi t hT hj)
      (pow_nonneg (div_nonneg (hb.trans hB).le hb.le) _)).trans_eq ?_)
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
