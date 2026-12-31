module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-! Selection of the dyadic radius of a peak in the planar threshold argument.
For a fixed inner window indexed by `i`, the observation radius at `k` is the
window width multiplied by `2^k`. The geometric bases are powers of two.
The decay constant may depend arbitrarily on the inner window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter
open scoped Topology

variable {D : ℕ → ℕ → ℝ} {B R U c C : ℝ} {n : ℕ → ℕ}

/-- The sequence index is sent to infinity only after fixing a relative radius. -/
def Large (D : ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ x : ℝ, ∃ j : ℕ, ∀ᶠ i in atTop, x < R^j * D i j

theorem large_of_lower (hB : 0 < B) (hR : B < R) (hc : 0 < c)
    (hl : ∀ j : ℕ, 1 ≤ j → ∀ᶠ i in atTop, c ≤ B^j * D i j) : Large D R := by
  intro x
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hB).mpr hR)
  obtain ⟨j,hj,hx⟩ := ((eventually_ge_atTop 1).and (ht.eventually (eventually_gt_atTop (x/c)))).exists
  refine ⟨j,?_⟩
  filter_upwards [hl j hj] with i hi
  refine ((div_lt_iff₀ hc).mp hx).trans_le
    ((mul_le_mul_of_nonneg_left hi (pow_nonneg (div_nonneg (hB.trans hR).le hB.le) _)).trans_eq ?_)
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]

theorem fixed_decay (hR : 0 < R) (hU : R < U) (hn : ∀ i j, 0 ≤ D i j)
    (h : ∀ i, ∃ A : ℝ, ∀ᶠ j in atTop, U^j * D i j ≤ A) (i : ℕ) :
    Tendsto (fun j => R^j * D i j) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := h i
  have hu := hR.trans hU
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR.le hu.le)
    ((div_lt_one hu).mpr hU)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using ht.mul_const A)
    (Eventually.of_forall fun j => mul_nonneg (pow_nonneg hR.le _) (hn i j)) ?_
  filter_upwards [hA] with j hj
  have he := mul_le_mul_of_nonneg_left hj (pow_nonneg (div_nonneg hR.le hu.le) j)
  rw [div_pow]
  rwa [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hu.ne')] at he

/-- For nonnegative dyadic measurements there is an exact maximum even
when the early rows vanish identically. -/
theorem tail_maximum {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (ht : Tendsto f atTop (𝓝 0)) (j : ℕ) :
    ∃ k ≥ j, ∀ l ≥ j, f l ≤ f k := by
  by_cases he : ∃ l ≥ j, 0 < f l
  · obtain ⟨l,hl,hp⟩ := he
    obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hp))
    obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image (Finset.Icc j (max l m)) f
      ⟨l,Finset.mem_Icc.mpr ⟨hl,le_max_left ..⟩⟩
    refine ⟨k,(Finset.mem_Icc.mp hk).1,fun a ha => ?_⟩
    rcases le_or_gt a (max l m) with h|h
    · exact hk' a (Finset.mem_Icc.mpr ⟨ha,h⟩)
    exact (hm a ((le_max_right ..).trans h.le)).le.trans
      (hk' l (Finset.mem_Icc.mpr ⟨hl,le_max_left ..⟩))
  exact ⟨j,le_rfl,fun l hl =>
    (le_of_not_gt fun hp => he ⟨l,hl,hp⟩).trans (hn j)⟩

/-- A common row-wise maximum and the two diverging quantities at it.
The last display of the peak construction only needs dyadic radii. -/
structure Peak (D : ℕ → ℕ → ℝ) (R : ℝ) (n : ℕ → ℕ) : Prop where
  one_lt : 1 < R
  nonneg : ∀ i j, 0 ≤ D i j
  anti : ∀ i, Antitone (D i)
  maximum : ∀ i j, R^j * D i j ≤ R^(n i) * D i (n i)
  height : Tendsto (fun i => R^(n i) * D i (n i)) atTop atTop
  scale : Tendsto n atTop atTop

theorem exists_peak (hR : 1 < R) (hn : ∀ i j, 0 ≤ D i j)
    (ha : ∀ i, Antitone (D i)) (hc : ∀ i, D i 0 ≤ C)
    (hd : ∀ i, Tendsto (fun j => R^j * D i j) atTop (𝓝 0))
    (hl : Large D R) : ∃ n, Peak D R n := by
  have hr := zero_lt_one.trans hR
  choose n _ hm using fun i => tail_maximum
    (fun j => mul_nonneg (pow_nonneg hr.le j) (hn i j)) (hd i) 0
  have hu := fun i j => hm i j (Nat.zero_le j)
  have ht : Tendsto (fun i => R^(n i) * D i (n i)) atTop atTop := by
    refine tendsto_atTop.mpr fun x => ?_
    obtain ⟨j,hj⟩ := hl x
    filter_upwards [hj] with i hi
    exact hi.le.trans (hu i j)
  refine ⟨n,hR,hn,ha,hu,ht,tendsto_atTop.mpr fun j => ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop (R^j*C))] with i hi
  by_contra! h
  exact hi.not_ge (mul_le_mul (pow_le_pow_right₀ hR.le h.le)
    ((ha i (Nat.zero_le _)).trans (hc i)) (hn ..) (pow_nonneg hr.le _))

namespace Peak

theorem pos (h : Peak D R n) : ∀ᶠ i in atTop, 0 < D i (n i) := by
  filter_upwards [h.height.eventually (eventually_gt_atTop 0)] with i hi
  exact pos_of_mul_pos_right hi (pow_nonneg (zero_le_one.trans h.one_lt.le) _)

theorem inner (h : Peak D R n) (i k : ℕ) (hk : k ≤ n i) :
    D i (n i-k) ≤ R^k * D i (n i) := by
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans h.one_lt) (n i-k))
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  exact h.maximum i _

theorem outer (h : Peak D R n) (i k : ℕ) :
    R^k * D i (n i+k) ≤ D i (n i) := by
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans h.one_lt) (n i))
  rw [← mul_assoc, ← pow_add]
  exact h.maximum i _

theorem subseq (h : Peak D R n) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Peak (D ∘ v) R (n ∘ v) :=
  ⟨h.one_lt,fun _ => h.nonneg _,fun _ => h.anti _,fun _ => h.maximum _,
    h.height.comp hv,h.scale.comp hv⟩

end Peak
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
