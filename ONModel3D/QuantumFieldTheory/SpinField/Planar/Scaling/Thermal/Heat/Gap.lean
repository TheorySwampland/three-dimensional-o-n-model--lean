module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition

/-! Choose the short cluster in `heated/local.md` (2)–(3).
The empty interval is selected from a fixed list of exponents. The
smallest candidate depends only on the arity and the target separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry

open Filter Set

variable {J : Type} [Fintype J] {a S : ℝ}

/-- A finite table of distances misses at least one of the disjoint
open intervals with adjacent exponents in ratio eight. -/
theorem gap (d : J → ℝ) (ha : 0 < a) (hS : 1 < S) :
    ∃ b ∈ Icc (a / 8 ^ Fintype.card J) a, ∀ i, d i ≤ S ^ (-8*b) ∨ S ^ (-b) ≤ d i := by
  let m := Fintype.card J
  let c := a / 8^m
  have hc : 0 < c := by unfold c; positivity
  let b (k : Fin (m+1)) := c * 8^k.val
  have hb (k) : b k ∈ Icc c a := by
    refine ⟨le_mul_of_one_le_right hc.le (one_le_pow₀ (by norm_num)), ?_⟩
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (Nat.le_of_lt_succ k.isLt)) hc.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  by_contra! h
  choose f hf using fun k => h (b k) (hb k)
  have hd : StrictAnti (d ∘ f) := by
    intro i j hij
    have h₁ : 8*b i ≤ b j := by
      unfold b
      rw [← mul_assoc, mul_comm (8 : ℝ) c, mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hc.le
    exact (hf j).2.trans_le ((Real.rpow_le_rpow_of_exponent_le hS.le
      (show -b j ≤ -8*b i by linarith)).trans (hf i).1.le)
  have hinj : Function.Injective f := Function.Injective.of_comp hd.injective
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

variable {X : Type*} [PseudoMetricSpace X] {x : J → X}

/-- All short neighbors of the chosen member are in the cluster.
The gap forces every internal pair to be short. -/
structure Isolated (x : J → X) (A : Finset J) (S b : ℝ) : Prop where
  pair : ∃ i ∈ A, ∃ j ∈ A, i ≠ j
  inner : ∀ i ∈ A, ∀ j ∈ A, dist (x i) (x j) ≤ S ^ (-8*b)
  outer : ∀ i ∈ A, ∀ j ∉ A, S ^ (-b) ≤ dist (x i) (x j)

/-- One uniform gain exponent for all nonterminal configurations. -/
theorem isolate (J : Type) [Fintype J] (ha : 0 < a) :
    ∃ α > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ x : J → X,
      (∃ i j, i ≠ j ∧ dist (x i) (x j) < S ^ (-a)) →
      ∃ b ∈ Icc α a, ∃ A, Isolated x A S b := by
  classical
  let α := a / 8 ^ Fintype.card (J × J)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (show 0 < 7*α by positivity)).eventually_gt_atTop 2]
    with S hS ht x hx
  obtain ⟨i, j, hij, hd⟩ := hx
  obtain ⟨b, hb, h⟩ := gap (fun k : J × J => dist (x k.1) (x k.2)) ha hS
  have hp := zero_lt_one.trans hS
  have hsep : 2 * S ^ (-8*b) < S ^ (-b) := by
    have he := ht.trans_le (Real.rpow_le_rpow_of_exponent_le hS.le
      (mul_le_mul_of_nonneg_left hb.1 (by norm_num : (0 : ℝ) ≤ 7)))
    have hprod := mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hp (-8*b))
    rwa [← Real.rpow_add hp, show 7*b + -8*b = -b by ring] at hprod
  let A := Finset.univ.filter (fun k => dist (x i) (x k) ≤ S ^ (-8*b))
  have hm (k) : k ∈ A ↔ dist (x i) (x k) ≤ S ^ (-8*b) := by simp [A]
  have hgap (k l) : dist (x k) (x l) ≤ S ^ (-8*b) ∨
      S ^ (-b) ≤ dist (x k) (x l) := h (k,l)
  refine ⟨b, hb, A, ⟨i, (hm i).mpr (by rw [dist_self]; positivity), j, ?_, hij⟩, ?_, ?_⟩
  · exact (hm j).mpr ((hgap i j).resolve_right (hd.trans_le
      (Real.rpow_le_rpow_of_exponent_le hS.le (neg_le_neg hb.2))).not_ge)
  · intro k hk l hl
    apply (hgap k l).resolve_right
    have hk' := (hm k).mp hk
    have hl' := (hm l).mp hl
    linarith only [hsep, hk', hl', dist_triangle_left (x k) (x l) (x i)]
  · intro k hk l hl
    apply (hgap k l).resolve_left
    have ht' := (hgap i l).resolve_left (mt (hm l).mpr hl)
    have hk' := (hm k).mp hk
    linarith only [hsep, ht', hk', dist_triangle (x i) (x k) (x l)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry
