module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Scale
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quiet window on a shrinking angle controls the earlier fixed
angles. Each comparison advances time by D. The total advance must fit
inside the quiet window after allowing any fixed bounded time shift. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter
open scoped Topology

theorem radius_room (D : ℝ) :
    Tendsto (fun i : ℕ => radius D i - D * i) atTop atTop := by
  refine (tendsto_radius (D := 0) le_rfl).congr fun i => ?_
  unfold radius
  ring

theorem summable_lossRate (C : ℝ) {γ : ℝ} (hγ : 0 < γ) : Summable (lossRate C γ) := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-γ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  refine (hs.mul_left C).congr fun k => ?_
  rw [lossRate, mul_comm (-γ), Real.exp_natCast_mul]

/-- The lower comparison uses angle order at a common time. The upper
comparison transports a single angle step at a summable cost. -/
structure Transport (M : ℕ → ℝ → ℝ) (T w : ℕ → ℝ) (D : ℝ) : Prop where
  threshold : Monotone T
  nonneg : 0 ≤ D
  cost : Summable w
  step : ∀ᶠ i in atTop, ∀ s : ℝ, T i ≤ s →
    M (i+1) s ≤ M i s ∧ M i s ≤ M (i+1) (s + D) + w i

variable {M : ℕ → ℝ → ℝ} {T w L t : ℕ → ℝ} {D q : ℝ} {k : ℕ → ℕ}

namespace Transport

/-- Accumulate the one-step bounds at their actual shifted times.
The threshold for the finest table suffices for the entire chain. -/
theorem chain (h : Transport M T w D) :
    ∀ᶠ i in atTop, ∀ j m : ℕ, i ≤ j → j ≤ m → ∀ s : ℝ, T m ≤ s →
      M m s ≤ M j s ∧
      M j s ≤ M m (s + D * ((m : ℝ) - j)) + ∑ d ∈ Finset.Ico j m, w d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.step
  filter_upwards [eventually_ge_atTop N] with i hi j m hij hjm s hs
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have hT := (h.threshold (Nat.le_succ m)).trans hs
    have hstep := hN m ((hi.trans hij).trans hjm)
    have hshift := mul_nonneg h.nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjm : (j : ℝ) ≤ m))
    have hnext := (hstep _ (hT.trans (le_add_of_nonneg_right hshift))).2
    obtain ⟨hlo, hhi⟩ := ih hT
    refine ⟨(hstep s hT).1.trans hlo, ?_⟩
    rw [Finset.sum_Ico_succ_top hjm, Nat.cast_succ,
      show s + D * ((m : ℝ) + 1 - j) = s + D * ((m : ℝ) - j) + D by ring]
    linarith only [hhi, hnext]

/-- Use a common threshold for every earlier angle above i and for all
shifts of absolute value at most A. Neither the number of steps nor the
speed of divergence of the window index enters the tail bound. -/
theorem uniform (h : Transport M T w D)
    (hroom : Tendsto (fun i : ℕ => L i - D * i) atTop atTop)
    (hk : Tendsto k atTop atTop)
    (ht : ∀ᶠ n in atTop, T (k n) + 2 * L (k n) ≤ t n)
    (hf : Flat (M ∘ k) (L ∘ k) t q) (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∀ j ∈ Set.Icc i (k n), ∀ u : ℝ,
      |u| ≤ A → |M j (t n + u) - q| < ε := by
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp h.cost _ (half_pos hε)
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  filter_upwards [h.chain, eventually_ge_atTop N] with i hc hi
  filter_upwards [ht, (hroom.comp hk).eventually_ge_atTop A, hf _ (half_pos hε)]
    with n hn hr hflat j hj u hu
  have hd : Disjoint (Finset.Ico j (k n)) F := by
    refine Finset.disjoint_left.mpr fun d hd hdF => ?_
    exact (Finset.mem_range.mp (hN hdF)).not_ge
      ((hi.trans hj.1).trans (Finset.mem_Ico.mp hd).1)
  have hcost := hF _ hd
  rw [Real.norm_eq_abs] at hcost
  change A ≤ L (k n) - D * k n at hr
  change ∀ v : ℝ, |v - t n| ≤ L (k n) → |M (k n) v - q| < ε / 2 at hflat
  have hA := (abs_nonneg u).trans hu
  have hL : A ≤ L (k n) := hr.trans (sub_le_self _ (mul_nonneg h.nonneg (Nat.cast_nonneg _)))
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hstart : T (k n) ≤ t n + u := by linarith only [hn, hL, hA, hu₁]
  obtain ⟨hlo, hhi⟩ := hc j (k n) hj.1 hj.2 (t n + u) hstart
  have hleft := hflat (t n + u) (by rw [add_sub_cancel_left]; exact hu.trans hL)
  have hshift := mul_nonneg h.nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hj.2 : (j : ℝ) ≤ k n))
  have hright := hflat (t n + u + D * ((k n : ℝ) - j)) <| abs_le.mpr
    ⟨by linarith only [hu₁, hshift, hL],
     by linarith only [hu₂, hr, mul_nonneg h.nonneg (Nat.cast_nonneg j)]⟩
  exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hleft).1, hε],
    by linarith only [hhi, (abs_lt.mp hright).2, (abs_lt.mp hcost).2]⟩

/-- Fix the angle first and then take times far out on the given sequence. -/
theorem reading (h : Transport M T w D)
    (hroom : Tendsto (fun i : ℕ => L i - D * i) atTop atTop)
    (hk : Tendsto k atTop atTop)
    (ht : ∀ᶠ n in atTop, T (k n) + 2 * L (k n) ≤ t n)
    (hf : Flat (M ∘ k) (L ∘ k) t q) (u : ℝ) : ReadingLimit M t u q := by
  intro ε hε
  filter_upwards [h.uniform hroom hk ht hf |u| ε hε] with i hi
  filter_upwards [hi, hk.eventually_ge_atTop i] with n hn hni
  exact hn i ⟨le_rfl, hni⟩ u le_rfl

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
