module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The finite work sum from a single comparison at each pair of dyadic angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

/-- One unequal-angle comparison with the smaller angle halved. This
is the integrated estimate multiplied by π. The frame difference
contains both endpoint contributions and the angular integral. -/
def Adjacent (V : ℕ → ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a t j, Real.pi * mass a (edge W a t (j + 1)) ≤
    radial G a t (j + 2) - radial G a t (j + 1) + frame V a t j - frame V a t (j + 2)

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

/-- The terms from the half-angle comparison telescope in two bands
for the angular table, and in one band for the radial part. -/
theorem Adjacent.sum (h : Adjacent V G W) (a : ℕ) (t : ℝ) (n : ℕ) :
    Real.pi * (∑ j ∈ Finset.range (n + 1), mass a (edge W a t j)) ≤
      Real.pi * mass a (edge W a t 0) + radial G a t (n + 1) - radial G a t 1 +
        frame V a t 0 + frame V a t 1 - frame V a t n - frame V a t (n + 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, h a t n]

theorem Adjacent.finite (h : Adjacent V G W) {a : ℕ} (hc : Controlled V G W a) :
    ∃ D : ℝ, ∀ n : ℕ, ∀ᶠ t in atTop, ∑ j ∈ Finset.range n, mass a (edge W a t j) ≤ D := by
  obtain ⟨C, hC, hb⟩ := hc
  refine ⟨7 * C / Real.pi, ?_⟩
  rintro (_ | n)
  · refine .of_forall fun t => ?_
    rw [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (by positivity) Real.pi_pos.le
  filter_upwards [hb 0, hb 1, hb n, hb (n+1)] with t h₀ h₁ hn hn'
  apply (le_div_iff₀' Real.pi_pos).mpr
  refine (h.sum a t n).trans ?_
  linarith only [h₀.2.2, (abs_le.mp hn'.2.1).2, (abs_le.mp h₁.2.1).1,
    (abs_le.mp h₀.1).2, (abs_le.mp h₁.1).2, (abs_le.mp hn.1).1, (abs_le.mp hn'.1).1]

/-- Use the smallest second radius as the simultaneous majorant.
For each fixed window, the finite sums are uniformly bounded along
every diverging realization. -/
def Directed.expense (hw : Directed W) (hv : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hn : First G) (hb : CompactBound V)
    (hs : Adjacent V G W) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) : Expense W t where
  cover a k i := edge W a (t i) k
  integrable a k i := by
    have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp
      (hw.integrable _ _ _ _ _)
  dominates a k i s _ y hy := by
    unfold edge
    rw [abs_of_nonneg (hw.nonneg _ _ _), abs_of_nonneg (hw.nonneg _ _ _)]
    exact hw.order _ _ (add_le_add le_rfl (abs_le.mp hy).1)
  finite a := by
    obtain ⟨D, hd⟩ := hs.finite (hw.controlled hv ho hn hb a)
    exact ⟨D, fun n => ht.eventually (hd n)⟩

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
