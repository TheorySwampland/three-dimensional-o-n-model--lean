module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mass comparison in growth/README.md uses one sequence of masses
throughout. The charge estimate can omit an initial number of segments and
all segments starting below a fixed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- M i is the mass after i selected segments. Unselected gaps leave
the mass unchanged. A charge is required only after I segments and at
outer dyadic exponents at least V. -/
structure MassBounds (x : ℕ → ℝ) (c τ : ℝ) (I V : ℕ) (L : List Segment) (M : ℕ → ℝ) : Prop where
  positive : ∀ i ≤ L.length, 0 < M i
  decreasing : ∀ i < L.length, M (i + 1) ≤ M i
  charge : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v →
    L[i].cost x c τ ≤ -Real.logb 2 (M (i + 1) / M i)

variable {x M : ℕ → ℝ} {η C c τ : ℝ} {I V k₀ k J N : ℕ} {s : Segment} {L : List Segment}

/-- A skipped segment has uniformly bounded cost, even for a long
segment whose actual increment is used instead of a lower growth rate. -/
theorem Segment.Valid.cost_le (hs : s.Valid x η k₀ k) (hg : Growth x C)
    (hc : 0 ≤ c) (hτ : 0 ≤ τ) : s.cost x c τ ≤ (k : ℝ) + C / 2 + c := by
  unfold Segment.cost
  split
  · rename_i hl
    rw [Segment.Valid, ite_eq_left hl] at hs
    have huv : s.u ≤ s.v := by omega
    have hd : (s.u : ℝ) + k = s.v := by exact_mod_cast hs.1
    have ht := mul_nonneg hτ (sub_nonneg.mpr (Nat.cast_le.mpr huv : (s.u : ℝ) ≤ s.v))
    linarith only [hg huv, ht, hd, hc]
  · linarith only [hg.nonneg, Nat.cast_nonneg (α := ℝ) k]

theorem MassBounds.tail (hM : MassBounds x c τ I V (s :: L) M) :
    MassBounds x c τ (I - 1) V L (fun i => M (i + 1)) := by
  refine ⟨fun i hi => hM.positive (i + 1) (Nat.succ_le_succ hi),
    fun i hi => hM.decreasing (i + 1) (Nat.succ_lt_succ hi), ?_⟩
  intro i hi hI hV
  exact hM.charge (i + 1) (Nat.succ_lt_succ hi) (by omega) hV

/-- At the head of a list, I + min V N bounds the number of possible
exceptions remaining. If this head is exceptional, the bound decreases
by at least one, since the next outer exponent is at most s.u < s.v. -/
private theorem MassBounds.total_aux (hM : MassBounds x c τ I V L M)
    (hg : Growth x C) (hL : Admissible x η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    totalCost x c τ L ≤ Real.logb 2 (M 0) - Real.logb 2 (M L.length) +
      ((I + min V N : ℕ) : ℝ) * ((k : ℝ) + C / 2 + c) := by
  have hC := hg.nonneg
  have hb : 0 ≤ (k : ℝ) + C / 2 + c := by positivity
  induction L generalizing M I N with
  | nil =>
    simp only [totalCost, List.map_nil, List.sum_nil, List.length_nil, sub_self, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hb
  | cons s L ih =>
    have hs := hL.valid s List.mem_cons_self
    have huv := hs.lt hk₀ hk
    have hvN := hL.bounded s List.mem_cons_self
    have h0 := hM.positive 0 (Nat.zero_le _)
    have h1 := hM.positive 1 (by simp)
    have ht := ih hM.tail hL.tail
    change totalCost x c τ L ≤ Real.logb 2 (M 1) - Real.logb 2 (M (L.length + 1)) +
      ((I - 1 + min V s.u : ℕ) : ℝ) * ((k : ℝ) + C / 2 + c) at ht
    rw [totalCost_cons, List.length_cons]
    by_cases h : I ≤ 0 ∧ V ≤ s.v
    · have hf : s.cost x c τ ≤ -Real.logb 2 (M 1 / M 0) :=
        hM.charge 0 (by simp) h.1 h.2
      rw [Real.logb_div h1.ne' h0.ne'] at hf
      have hcount : I - 1 + min V s.u ≤ I + min V N := by omega
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hb
      linarith only [hf, ht, he]
    · have hf := hs.cost_le hg hc hτ
      have hd := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h1 (hM.decreasing 0 (by simp))
      have hcount : I - 1 + min V s.u + 1 ≤ I + min V N := by omega
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hb
      rw [Nat.cast_succ] at he
      linarith only [hf, hd, ht, he]

/-- Sum the costs against the negative logarithm of the final mass
ratio. The entire error is independent of N and of the chosen list. -/
theorem MassBounds.total (hM : MassBounds x c τ I V L M)
    (hg : Growth x C) (hL : Admissible x η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    totalCost x c τ L ≤ -Real.logb 2 (M L.length / M 0) +
      ((I : ℝ) + V) * ((k : ℝ) + C / 2 + c) := by
  rw [Real.logb_div (hM.positive _ le_rfl).ne' (hM.positive 0 (Nat.zero_le _)).ne', neg_sub]
  refine (hM.total_aux hg hL hk₀ hk hc hτ).trans (add_le_add_right ?_ _)
  have hC := hg.nonneg
  rw [Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr (min_le_left V N)) _)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
