module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Select the inexpensive radial comparison before taking the mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter Set
open scoped Topology

namespace Radial

/-- The index of the last angle is fixed before taking the mesh small.
A logarithmic bound is enough to find one cheap band at each later mesh. -/
structure LogCost (u : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ u j i
  sum : ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ i in atTop,
    ∑ j ∈ Finset.range m, u j i ≤ C * (1 + Real.log ((m : ℝ) + 1))

private theorem cheap (C : ℝ) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ C * (1 + Real.log ((m : ℝ) + 1)) < ((m : ℝ) - N) * ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h₁ : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlim := ((h₁.add hlog).const_mul C)
  rw [zero_add, mul_zero] at hlim
  obtain ⟨m, hm, hm'⟩ := ((hlim.eventually_lt_const (half_pos he)).and
    (eventually_ge_atTop (2 * N + 1))).exists
  rw [← add_div, ← mul_div_assoc] at hm
  have hsmall := (div_lt_iff₀ (show 0 < (m : ℝ) + 1 by positivity)).mp hm
  have hcast : 2 * (N : ℝ) + 1 ≤ m := by exact_mod_cast hm'
  refine ⟨m, by omega, hsmall.trans_le ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hcast he.le]

theorem LogCost.choose {u : ℕ → ℕ → ℝ} (h : LogCost u) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ i in atTop, ∃ j ∈ Finset.Ico N m, u j i ≤ ε := by
  obtain ⟨C, hc⟩ := h.sum
  obtain ⟨m, hm, hlow⟩ := cheap C he N
  refine ⟨m, ?_⟩
  filter_upwards [hc m] with i hi
  by_contra! hn
  have hs : ∑ _j ∈ Finset.Ico N m, ε ≤ ∑ j ∈ Finset.range m, u j i :=
    (Finset.sum_le_sum (s := Finset.Ico N m) (f := fun _ => ε)
      (g := fun j => u j i) (fun j hj => (hn j hj).le)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        (fun j _ _ => h.nonneg j i))
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm] at hs
  exact hlow.not_ge (hs.trans hi)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
