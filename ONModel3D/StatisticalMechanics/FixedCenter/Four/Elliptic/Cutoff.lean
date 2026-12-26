module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Caccioppoli
import Mathlib.Tactic.Positivity

/-! Letting the cutoff radii tend to infinity costs only the original
weighted square integral, since each conductance is dominated by a
constant times the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {f ρ φ : (ι → ℝ) → ℝ}

def cutoff (ι : Type) [Fintype ι] (n : ℕ) : ContDiffBump (0 : ι → ℝ) :=
  bump ι (n+1) (by positivity)

theorem eventually_cutoff {K : Set (ι → ℝ)} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, cutoff ι n x = 1 := by
  obtain ⟨R,_,hr⟩ := exists_bump hk
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)]
    with n hn x hx
  exact (cutoff ι n).one_of_mem_closedBall
    (closedBall_subset_closedBall (hn.trans (le_add_of_nonneg_right zero_le_one)) (hr hx))

variable [DecidableEq ι] {A : ι → (ι → ℝ) → ℝ}

theorem cutoff_zero (ha : ∀ i, ContDiff ℝ 1 (A i)) (hp : ∀ i x, 0 < A i x)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x) (hf : LocalSq f)
    (hi : Integrable (fun x => ρ x * f x^2)) (j : ι) :
    Tendsto (fun n => ∫ x, A j x * (D j (cutoff ι n) x)^2 * f x^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hc
  obtain ⟨M,hM,hm⟩ := exists_D_bump_bound j
  have hd (n : ℕ) (x : ι → ℝ) : |D j (cutoff ι n) x| ≤ scale n * M := by
    rw [scale, one_div, le_inv_mul_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    exact hm _ (by positivity) _
  let I := ∫ x, ρ x * f x^2
  have ht := (((scale_zero.mul_const M).pow 2).mul_const C).mul_const I
  simp only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n =>
    integral_nonneg fun x => mul_nonneg (mul_nonneg (hp j x).le (sq_nonneg _))
      (sq_nonneg _)) fun n => ?_
  let b := cutoff ι n
  have hj : Integrable (fun x => A j x * (D j b x)^2 * f x^2) :=
    hf.integrable_weight ((ha j).continuous.mul ((continuous_D (c1 b.contDiff) j).pow 2))
      (compact_sq (compact_D b.hasCompactSupport j)).mul_left
  unfold I
  rw [← integral_const_mul]
  refine integral_mono hj (hi.const_mul _) fun x => ?_
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hd n x) 2
  rw [sq_abs] at hs
  have he := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hs (hp j x).le).trans
      (mul_le_mul_of_nonneg_right (hb j x) (sq_nonneg _))) (sq_nonneg (f x))
  exact he.trans_eq (by ring)

theorem Harmonic.test_zero (h : Harmonic A f) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hp : ∀ i x, 0 < A i x) (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x)
    (hf : LocalSq f) (hi : Integrable (fun x => ρ x * f x^2)) (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (i : ι) : ∫ x, f x * D i φ x = 0 := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (cutoff_zero ha hp hc hf hi j).const_mul 6
  have hs := ht.mul_const (∫ x, φ x^2 / A i x)
  simp only [mul_zero, Finset.sum_const_zero, zero_mul] at hs
  have h0 : (∫ x, f x * D i φ x)^2 ≤ 0 := by
    refine ge_of_tendsto hs ?_
    filter_upwards [eventually_cutoff (compact_D hk i).isCompact] with n hn
    exact h.caccioppoli ha hp hf (c1 (cutoff ι n).contDiff)
      (cutoff ι n).hasCompactSupport hφ hk i hn
  exact sq_eq_zero_iff.mp (h0.antisymm (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
