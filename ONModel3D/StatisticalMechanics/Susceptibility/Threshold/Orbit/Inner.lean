module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Peak
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic radii approaching the inner end of a peak. A maximum is taken
in the limiting sequence. Its comparison with the entire preceding lattice
history then holds for each fixed radius and all sufficiently fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter
open scoped Topology

variable {D : ℕ → ℕ → ℝ} {R U : ℝ} {n k : ℕ → ℕ} {A : ℕ → ℝ}

/-- Inverse radius `2^k` in peak units. Only the tail where `n i ≥ k`
and the denominator is strictly positive is used in limits. -/
def inward (D : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (k i : ℕ) : ℝ :=
  D i (n i-k) / D i (n i)

theorem Peak.bounds (h : Peak D R n) :
    ∀ᶠ i in atTop, ∀ j, inward D n j i ∈ Set.Icc 1 (R^j) := by
  filter_upwards [h.pos] with i hi j
  refine ⟨(one_le_div hi).mpr (h.anti i (Nat.sub_le ..)),(div_le_iff₀ hi).mpr ?_⟩
  rcases le_total j (n i) with hj|hj
  · exact h.inner i j hj
  rw [Nat.sub_eq_zero_of_le hj]
  have hu := h.inner i (n i) le_rfl
  rw [Nat.sub_self] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_lt.le hj) hi.le)

/-- A single subsequence realizes every fixed inner ratio. -/
theorem Peak.ratios (h : Peak D R n) :
    ∃ (v : ℕ → ℕ) (A : ℕ → ℝ), StrictMono v ∧ Peak (D ∘ v) R (n ∘ v) ∧
      (∀ j, A j ∈ Set.Icc 1 (R^j)) ∧
      ∀ j, Tendsto (inward (D ∘ v) (n ∘ v) j) atTop (𝓝 (A j)) := by
  have hc : IsCompact {a : ℕ → ℝ | ∀ j, a j ∈ Set.Icc 1 (R^j)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨a,ha,v,hv,hl⟩ :=
    hc.tendsto_subseq' (x := fun i j => inward D n j i) h.bounds.frequently
  exact ⟨v,a,hv,h.subseq hv.tendsto_atTop,ha,fun j => tendsto_pi_nhds.mp hl j⟩

private theorem inner_tail {a : ℕ → ℕ → ℝ}
    (hr : 0 < R) (hu : R < U) (ha : ∀ j, A j ∈ Set.Icc 1 (R^j))
    (ht : ∀ j, Tendsto (a j) atTop (𝓝 (A j)))
    (hh : ∀ᶠ i in atTop, ∀ j, a j i ≤ R^j) (j : ℕ) :
    ∃ k ≥ j, ∀ᶠ i in atTop, ∀ l ≥ k, a l i ≤ 2 * U^(l-k) * a k i := by
  have hU := hr.trans hu
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hU.le)
    ((div_lt_one hU).mpr hu)
  have hp (l : ℕ) := div_pos (zero_lt_one.trans_le (ha l).1) (pow_pos hU l)
  have he : Tendsto (fun l => A l / U^l) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    · exact fun l => (hp l).le
    intro l
    change A l / U^l ≤ (R/U)^l
    rw [div_pow]
    exact div_le_div_of_nonneg_right (ha l).2 (pow_nonneg hU.le _)
  obtain ⟨k,hk,hm⟩ := tail_maximum (fun l => (hp l).le) he j
  have ht' (l : ℕ) := (ht l).div_const (U^l)
  have hs := (ht' k).const_mul 2
  have hc : A k / U^k < 2 * (A k / U^k) := by linarith only [hp k]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg.eventually_lt_const (hp k))
  have hfin : ∀ᶠ i in atTop, ∀ l ∈ Finset.Icc k M,
      a l i / U^l < 2 * (a k i / U^k) := by
    rw [eventually_all_finset]
    intro l hl
    exact (ht' l).eventually_lt hs ((hm l (hk.trans (Finset.mem_Icc.mp hl).1)).trans_lt hc)
  refine ⟨k,hk,?_⟩
  filter_upwards [hh,hfin,hs.eventually_const_lt hc] with i hi hi' hi'' l hl
  have h : a l i / U^l ≤ 2 * (a k i / U^k) := by
    rcases le_or_gt l M with h|h
    · exact (hi' l (Finset.mem_Icc.mpr ⟨hl,h⟩)).le
    have hx := hM l h.le
    rw [div_pow] at hx
    exact (div_le_div_of_nonneg_right (hi l) (pow_nonneg hU.le _)).trans
      (hx.trans hi'').le
  apply ((div_le_iff₀ (pow_pos hU l)).mp h).trans_eq
  rw [pow_sub₀ _ hU.ne' hl]
  ring

/-- The starting scale term in the stronger history is negligible.
Both the denominator and the exponent change from those of the original peak. -/
theorem Peak.height_inside (h : Peak D R n) (hu : R < U) (k : ℕ) :
    Tendsto (fun i => U^(n i-k) * D i (n i-k)) atTop atTop := by
  have hr := zero_lt_one.trans h.one_lt
  have hU := hr.trans hu
  refine tendsto_atTop_mono' _ ?_ (h.height.atTop_div_const (pow_pos hU k))
  filter_upwards [h.scale.eventually (eventually_ge_atTop k)] with i hi
  rw [pow_sub₀ _ hU.ne' hi, ← div_eq_mul_inv, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hr.le hu.le _)
    (h.anti i (Nat.sub_le ..)) (h.nonneg ..) (pow_nonneg hU.le _)) (pow_nonneg hU.le _)

/-- A sequence of inner dyadic levels. The ratio converges for each fixed
level, and its entire inward history satisfies one inequality on that tail. -/
structure Inside (D : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (U : ℝ) (k : ℕ → ℕ)
    (A : ℕ → ℝ) : Prop where
  cofinal : Tendsto k atTop atTop
  positive : ∀ j, 0 < A j
  limit : ∀ j, Tendsto (inward D n (k j)) atTop (𝓝 (A j))
  height : ∀ j, Tendsto (fun i => U^(n i-k j) * D i (n i-k j)) atTop atTop
  history : ∀ j, ∀ᶠ i in atTop, k j ≤ n i ∧ ∀ l ≤ n i-k j,
    D i l ≤ 2 * U^(n i-k j-l) * D i (n i-k j)

theorem Peak.inside (h : Peak D R n) (hu : R < U)
    (ht : ∀ j, Tendsto (inward D n j) atTop (𝓝 (A j))) :
    ∃ k : ℕ → ℕ, Inside D n U k (A ∘ k) := by
  have ha (j : ℕ) : A j ∈ Set.Icc 1 (R^j) :=
    isClosed_Icc.mem_of_tendsto (ht j) (h.bounds.mono fun _ hi => hi j)
  choose k hk hhist using inner_tail (zero_lt_one.trans h.one_lt) hu ha ht
    (h.bounds.mono fun _ hi j => (hi j).2)
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,fun _ => zero_lt_one.trans_le (ha _).1,
    fun j => ht (k j),fun j => h.height_inside hu (k j),fun j => ?_⟩
  filter_upwards [h.pos,h.scale.eventually (eventually_ge_atTop (k j)),hhist j] with i hi hki hl
  refine ⟨hki,fun l hle => ?_⟩
  have hb := hl (n i-l) (by omega)
  rw [inward,inward,Nat.sub_sub_self (by omega : l ≤ n i),Nat.sub_right_comm (n i) l (k j),
    ← mul_div_assoc] at hb
  exact (div_le_div_iff_of_pos_right hi).mp hb

theorem Inside.radius (h : Inside D n U k A) :
    Tendsto (fun j => ((2:ℝ)^k j)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h.cofinal)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
