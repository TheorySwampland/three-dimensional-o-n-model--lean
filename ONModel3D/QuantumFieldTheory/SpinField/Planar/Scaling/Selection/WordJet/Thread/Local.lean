module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local change of base is measured against unconditioned table
masses. Lifting the absolute discrepancy to the whole history on
accepted local records costs only a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset PowerSeries
open Meet.Sparse
open scoped Classical

theorem relative_norm {p q : ℝ} (hq : 0 < q) (k : ℕ) (a : ℝ) (f g : Direction) :
    q * testNorm k a (C (p/q) * f - g) = testNorm k a (C p * f - C q * g) := by
  have h := test_scale k a q (C (p/q) * f - g)
  rw [abs_of_pos hq, mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hq.ne'] at h
  exact h.symm

/-- The two local densities, relative to each point's own marginal. -/
structure Local {P : Meet.Pair} (M : Marginal P) where
  source : M.data.Ω → Shift
  target : M.data.Ω → Direction

namespace Local

variable {P : Meet.Pair} {M : Marginal P} (u : Local M) (k m : ℕ) (a : ℝ)

def discrepancy (y : M.data.Ω) : ℝ :=
  testNorm k a (C (M.data.p y) * u.target y - C (M.data.q y) * read m (u.source y))

def variation : ℝ := ∑ y ∈ M.data.atoms, u.discrepancy k m a y

def relative (x : P.Ω) : ℝ :=
  testNorm k a (C (M.data.p (M.read x) / M.data.q (M.read x)) *
    u.target (M.read x) - read m (u.source (M.read x)))

theorem lift {g : Finset P.Ω} {τ : ℝ} (hτ : τ ≤ 1/4) (hg : g ⊆ P.atoms)
    (hgood : ∀ x ∈ g, M.read x ∉ M.data.bad τ) :
    ∑ x ∈ g, (P.p x + P.q x) * u.relative k m a x ≤ 3 * u.variation k m a := by
  rw [variation, mul_sum, ← sum_fiberwise_of_maps_to (fun x hx => M.maps x (hg hx))]
  refine sum_le_sum fun y hy => ?_
  let S := g.filter fun x => M.read x = y
  by_cases h : S.Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hxg, hxy⟩ := mem_filter.mp hx
    obtain ⟨hp, hq, hl⟩ := M.accepted (hg hxg) (hgood x hxg)
    rw [hxy] at hp hq hl
    have hc := (compare_mass hp hq hl hτ).1
    have hs : ∑ x ∈ S, (P.p x + P.q x) ≤ 3 * M.data.q y := by
      refine le_trans (b := ∑ x ∈ P.atoms with M.read x = y, (P.p x + P.q x))
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hg) ?_) ?_
      · intro z hz _
        exact add_nonneg (P.left _ (mem_filter.mp hz).1) (P.right _ (mem_filter.mp hz).1)
      · rw [M.law y hy]
        linarith only [hc]
    let E := testNorm k a (C (M.data.p y / M.data.q y) * u.target y - read m (u.source y))
    have he z (hz : z ∈ S) : u.relative k m a z = E := by
      rw [relative, (mem_filter.mp hz).2]
    rw [sum_congr rfl (fun z hz => by rw [he z hz]), ← sum_mul]
    refine (mul_le_mul_of_nonneg_right hs (apply_nonneg _ _)).trans_eq ?_
    rw [mul_assoc, relative_norm hq]
    rfl
  · rw [show g.filter (fun x => M.read x = y) = ∅ from not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact mul_nonneg (by norm_num) (apply_nonneg _ _)

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
