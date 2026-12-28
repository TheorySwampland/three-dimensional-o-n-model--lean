module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend the raw diagonal estimate to any compact set of time labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- Local bound on the negative part of the radial comparison at the
first angle. The time threshold is allowed to depend on the length. -/
def First (G : ℕ → ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, ∀ᶠ s in atTop, retreat G L s ≤ C

/-- Uniform in angle and the pair of labels on a fixed time window.
The threshold is chosen separately for each angle. -/
def CompactBound (V : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ᶠ s in atTop, ∀ x ∈ band a, ∀ y ∈ band a,
    |V k (s + x) (s + y)| ≤ C

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

private theorem terminal_bound (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hw : ∀ k u v, 0 ≤ W k u v)
    {a : ℕ} {s x y D : ℝ}
    (hb : ∀ r ∈ band a, retreat G (2 * a) (s + r) ≤ D)
    (hx : x ∈ band a) (hy : y ∈ band a) (k : ℕ) :
    V k (s + x) (s + y) ≤ V k (s + a) (s + a) + Real.pi * D ∧
    V k (s + -(a : ℝ)) (s + -(a : ℝ)) ≤ V k (s + x) (s + y) + Real.pi * D := by
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  have hs (u v : ℝ) (hu : u ∈ band a) (hv : v ∈ band a) (hle : u ≤ v) :
      u - v ∈ Icc (-(2 * (a : ℝ))) 0 :=
    ⟨by linarith only [hu.1, hv.2], sub_nonpos.mpr hle⟩
  have he (u v : ℝ) : s + v + (u - v) = s + u := by ring
  constructor
  · have ht := h.retreat_bound ho hw k (hs _ _ hx ⟨ha, le_rfl⟩ hx.2)
      (hs _ _ hy ⟨ha, le_rfl⟩ hy.2) (s + a)
    rw [he, he] at ht
    exact ht.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hb _ ⟨ha, le_rfl⟩) Real.pi_pos.le))
  · have h₁ := h.first_leg ho hw k (hs _ _ ⟨le_rfl, ha⟩ hx hx.1)
      (s + x) (-(a : ℝ) - x)
    have h₂ := h.first_leg ho hw k (hs _ _ ⟨le_rfl, ha⟩ hy hy.1)
      (s + y) (x - y)
    simp only [he] at h₁ h₂
    rw [h.symm k (s + -(a : ℝ)), h.symm k (s + y)] at h₂
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (hb _ hx) Real.pi_pos.le,
      mul_le_mul_of_nonneg_left (hb _ hy) Real.pi_pos.le]

/-- Move the upper diagonal estimate from the end of the window,
and the lower estimate from its beginning. -/
theorem Variation.compact_bound (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hw : ∀ k u v, 0 ≤ W k u v) (hn : First G)
    (hv : ∀ i j, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hu : ∃ A, ∀ᶠ s in atTop, V 0 s s ≤ A)
    {C : ℝ} (hd : Diagonal V C) : CompactBound V := by
  intro a
  obtain ⟨D, hD⟩ := hn (2 * a) (by positivity)
  obtain ⟨A, hA⟩ := hu
  obtain ⟨T, hT⟩ := eventually_atTop.mp hD
  refine ⟨|A| + |C| + Real.pi * |D|, by positivity, fun k => ?_⟩
  obtain ⟨m, hm, hkm⟩ := (hd.and (eventually_ge_atTop k)).exists
  filter_upwards [eventually_ge_atTop (T + a), (tendsto_atTop_add_const_right atTop
      (a : ℝ) tendsto_id).eventually hA,
    (tendsto_atTop_add_const_right atTop (-(a : ℝ)) tendsto_id).eventually hm]
    with s hs hright hleft x hx y hy
  simp only [id_eq] at hright hleft
  have hb (r : ℝ) (hr : r ∈ band a) : retreat G (2 * a) (s + r) ≤ D :=
    hT _ (by linarith only [hs, hr.1])
  obtain ⟨hi, hl⟩ := terminal_bound h ho hw hb hx hy k
  have hp := mul_le_mul_of_nonneg_left (le_abs_self D) Real.pi_pos.le
  have hu' := (hv 0 k (Nat.zero_le _) _ _).trans hright
  have hl' := (abs_le.mp hleft).1.trans (hv k m hkm _ _)
  exact abs_le.mpr ⟨by linarith only [abs_nonneg A, le_abs_self C, hl, hp, hl'],
    by linarith only [abs_nonneg C, le_abs_self A, hi, hp, hu']⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
