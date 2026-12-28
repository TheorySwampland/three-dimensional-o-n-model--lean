module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Test
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-! Fixed physical tests identify the additive constant in a time profile.
The limiting cap may depend on the field discontinuously. Only its
finite truncations are used as continuous upper bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- The first index is the window length, the second its smooth test,
and the third the increasing refinement of the cap. -/
structure Experiment (K : Set X) where
  impulse : ℝ → ℕ → X → ℝ
  cap : ℝ → ℕ → ℕ → X → ℝ
  impulse_cont : ∀ T > 0, ∀ n, ContinuousOn (impulse T n) K
  cap_cont : ∀ T > 0, ∀ n j, ContinuousOn (cap T n j) K
  order : ∀ P ∈ K, ∀ T > 0, ∀ n, Monotone (fun j => cap T n j P)

namespace Experiment

variable {E : Experiment K} {D : Delay} {P : X} {C T : ℝ} {f g v : ℝ → ℝ}

/-- Half the impulse minus cap, in the normalization of a pair average. -/
def reading (E : Experiment K) (T : ℝ) (n j : ℕ) (P : X) : ℝ :=
  (E.impulse T n P - E.cap T n j P) / 2

/-- The limiting loop reading includes the signed radial term. -/
def Reports (E : Experiment K) (D : Delay) (P : X) (f v : ℝ → ℝ) : Prop :=
  ∀ T > 0, ∀ n, Tendsto (fun j => E.reading T n j P) atTop (𝓝 (tested (D.signal f v) T n))

/-- Subtract the tested constant to obtain an integrand of known sign. -/
def adjusted (E : Experiment K) (C T : ℝ) (n j : ℕ) (P : X) : ℝ :=
  E.reading T n j P - (∫ s in (0 : ℝ)..T, cutoff T n s) * C

theorem adjusted_cont (E : Experiment K) (C : ℝ) (hT : 0 < T) (n j : ℕ) :
    ContinuousOn (E.adjusted C T n j) K :=
  (((E.impulse_cont T hT n).sub (E.cap_cont T hT n j)).div_const _).sub continuousOn_const

theorem Reports.limit (h : E.Reports D P f v) (hf : Trace f v C)
    (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => E.adjusted C T n j P) atTop
      (𝓝 (tested (fun t => D.signal f v t - C) T n)) := by
  rw [tested_sub_const (hf.signal_integrable D 0 T)]
  exact (h T hT n).sub_const _

theorem Reports.bound (h : E.Reports D P f v) (hf : Trace f v C) (hP : P ∈ K)
    (hT : 0 < T) (n j : ℕ) : D.balance f v C T ≤ E.adjusted C T n j P := by
  apply (hf.balance_le D hT.le n).trans
  refine le_of_tendsto (h.limit hf hT n) ?_
  filter_upwards [eventually_ge_atTop j] with l hl
  exact sub_le_sub (div_le_div_of_nonneg_right
    (sub_le_sub le_rfl (E.order P hP T hT n hl)) zero_le_two) le_rfl

theorem Reports.approx (h : E.Reports D P f v) (hf : Trace f v C)
    (hT : 0 < T) {b : ℝ} (hb : D.balance f v C T < b) :
    ∃ n j : ℕ, E.adjusted C T n j P < b := by
  rw [Delay.balance, max_eq_left hT.le] at hb
  have hi : IntervalIntegrable (fun t => D.signal f v t - C) volume 0 T :=
    (hf.signal_integrable D 0 T).sub intervalIntegrable_const
  obtain ⟨n, hn⟩ := ((tested_limit hT.le hi).eventually_lt_const hb).exists
  obtain ⟨j, hj⟩ := ((h.limit hf hT n).eventually_lt_const hn).exists
  exact ⟨n, j, hj⟩

/-- Equal physical limits give equal profiles, even when they came from
unrelated realizations and different choices of subsequence. -/
theorem Reports.unique (h : E.Reports D P f v) (h' : E.Reports D P g v)
    (hf : Trace f v C) (hg : Trace g v C) (hP : P ∈ K) : f = g := by
  refine hf.eq_of_balance hg D (le_antisymm ?_ ?_)
  · by_contra! hlt
    obtain ⟨n, j, hj⟩ := h'.approx hg zero_lt_one hlt
    exact hj.not_ge (h.bound hf hP zero_lt_one n j)
  · by_contra! hlt
    obtain ⟨n, j, hj⟩ := h.approx hf zero_lt_one hlt
    exact hj.not_ge (h'.bound hg hP zero_lt_one n j)

theorem upper_balance {F U : X → ℝ → ℝ}
    (hf : ∀ P ∈ K, Trace (F P) (U P) C)
    (hr : ∀ P ∈ K, E.Reports D P (F P) (U P)) (T : ℝ) :
    UpperSemicontinuousOn (fun P => D.balance (F P) (U P) C T) K := by
  rcases le_or_gt T 0 with hT | hT
  · simp only [Delay.balance, max_eq_right hT, intervalIntegral.integral_same]
    exact continuousOn_const.upperSemicontinuousOn
  intro P hP b hb
  obtain ⟨n, j, hj⟩ := (hr P hP).approx (hf P hP) hT hb
  filter_upwards [self_mem_nhdsWithin,
    ((E.adjusted_cont C hT n j P hP).tendsto.eventually_lt_const hj)] with Q hQ hq
  exact ((hr Q hQ).bound (hf Q hQ) hQ hT n j).trans_lt hq

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
