module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Parity
import Mathlib.Tactic.Linarith

/-! Simultaneous propagation of the nonlinear error and spin parity.
The spaces need not be the same at successive levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Filter
open scoped Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Local data used at one step, also for a scalar pressure per cell. -/
structure Transfer (B : V) (g : V →L[ℝ] V) (G : W →L[ℝ] W)
    (T : V → W) (D : V → V →L[ℝ] W) (r C L : ℝ) : Prop where
  regular : Regular T D r C
  normalized : T 0 = 0
  linear : ‖D B‖ ≤ L
  base : (G ∘ T) =ᶠ[𝓝 B] (T ∘ g)
  zero : (G ∘ T) =ᶠ[𝓝 0] (T ∘ g)

variable {r C L M u ρ ε : ℝ}

/-- Moving to a small background changes the coarse derivative bound
by at most one. -/
theorem linear_bound {T : V → W} {D : V → V →L[ℝ] W} {B : V}
    (h : Regular T D r C) (hb : ‖B‖ ≤ r) (hs : C*‖B‖ ≤ 1) (h0 : ‖D 0‖ ≤ L) :
    ‖D B‖ ≤ L+1 := by
  have he := h.derivative (hb.trans (le_add_of_nonneg_right h.radius))
    (Z := 0) (by simpa using add_nonneg h.radius h.radius)
  rw [sub_zero] at he
  linarith [norm_sub_norm_le (D B) (D 0)]

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  {s : ∀ j, State (E j)} {g : ∀ j, E j →L[ℝ] E j} {m j : ℕ}

/-- A finite trajectory with specified zero and first order controls.
Only its microscopic nonlinear error is assumed small. -/
structure Trajectory (s : ∀ j, State (E j)) (g : ∀ j, E j →L[ℝ] E j) (m : ℕ)
    (r C L M u ρ ε : ℝ) : Prop where
  initial : ‖(s 0).error‖ ≤ M * size ε u m 0 ^ 2
  parity : (s 0).Parity (g 0)
  control : ∀ j ≤ m, (s j).Control r C (size ε u m j) (ρ^j)
  step : ∀ j < m, ∃ (T : E j → E (j+1)) (D : E j → E j →L[ℝ] E (j+1)),
    Transfer (s j).B (g j) (g (j+1)) T D r C L ∧ s (j+1) = (s j).next T D

namespace Trajectory

variable (a : Trajectory s g m r C L M u ρ ε)
include a

theorem sign (hj : j ≤ m) : (s j).Parity (g j) := by
  induction j with
  | zero => exact a.parity
  | succ j ih =>
    obtain ⟨T, D, h, e⟩ := a.step j hj
    rw [e]
    have hr := h.regular.radius
    have hk := a.control j (Nat.le_of_succ_le hj)
    exact (ih (Nat.le_of_succ_le hj)).next
      (h.regular.first _ (hk.base.trans (le_add_of_nonneg_right hr)))
      (h.regular.first _ (by simpa using add_nonneg hr hr)) h.base h.zero

variable (b : Bounds r C L M u ρ ε)
include b

theorem quadratic (hj : j ≤ m) : ‖(s j).error‖ ≤ M * size ε u m j ^ 2 * ρ^j := by
  refine b.iterate (e := fun i => ‖(s i).error‖) a.initial ?_ hj
  intro i hi hh
  obtain ⟨T, D, h, e⟩ := a.step i hi
  rw [e]
  obtain ⟨hr, hq, _⟩ := b.small_at m i
  exact (a.control i hi.le).step h.regular h.normalized h.linear
    (pow_le_one₀ b.decay b.bounded) hr hq hh

/-- The odd linear responses drop out of every per-cell pressure. -/
theorem pressure (hj : j ≤ m) {P : E j → ℝ} {D : E j → E j →L[ℝ] ℝ}
    (h : Transfer (s j).B (g j) (.id ℝ ℝ) P D r C L) :
    |P (s j).X - P (s j).B - P (s j).Y| ≤
      ((L+1)*M + cost C) * size ε u m j ^ 2 * ρ^j := by
  obtain ⟨hr, hq, hs⟩ := b.small_at m j
  have hh := a.quadratic b hj
  refine ((a.sign hj).pressure (a.control j hj) h.regular h.normalized h.linear
    h.base h.zero (pow_le_one₀ b.decay b.bounded) hr hq (hh.trans hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh (add_nonneg b.linear zero_le_one)]

end Trajectory

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
