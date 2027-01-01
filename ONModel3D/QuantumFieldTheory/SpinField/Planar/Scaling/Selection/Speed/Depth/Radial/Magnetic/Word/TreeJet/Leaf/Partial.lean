module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restrict the exceptional-set cost to a subword. The degree factors are paid as in the full product, with the original exceptional probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}

theorem partial_cost (hB : 1 ≤ B)
    (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    {s : Finset t.Ω} (h : s ⊆ t.atoms) (he : 0 ≤ e) (hw : 0 ≤ W)
    (hp : ∑ x ∈ s, t.q x ≤ e^4) (hm : t.moment k 1 (4*k) ≤ W^4)
    {u : Finset (Option t.I)} (hu : u ⊆ t.legs.insertNone) :
    ∑ x ∈ s, t.q x * testNorm k 1 (∏ i ∈ u, t.source x i) ≤
      (k+1:ℝ) * (e * W * (2*B)^u.card) := by
  have hb : 0 ≤ 2*B := by linarith
  have hl : Subword t.atoms t.q u t.baseline B := fun _ hv =>
    t.subword hB hs _ (hv.trans hu)
  have ha := fourth_tail (A := t.size k 1) (pow_nonneg hb _) he hw h t.q_nonneg hp
    (hl.padded hB t.q_nonneg) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := h hx
  rw [mul_left_comm (k+1:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (t.q_nonneg _ hx')
  have hs' := t.one_le_size k 1 x
  have hn : 0 ≤ ∏ i ∈ u, (t.baseline x i + 1) :=
    prod_nonneg fun i _ => add_nonneg ((apply_nonneg _ _).trans (t.baseline_eq x hx' i).le) zero_le_one
  rw [testNorm,radius_eq]
  calc
    _ ≤ ∑ _ ∈ range (k+1), t.size k 1 x ^ k * ∏ i ∈ u, (t.baseline x i + 1) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_one,one_pow,mul_one]
      have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
      exact (coeff_product (N := realNorm) (by simp) _ _ (t.baseline x) hs'
        (fun i _ => (t.baseline_eq x hx' i).le)
        (fun i hi => t.positive le_rfl k x i (hu hi)) hd').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs' hd') hn)
    _ = _ := by simp [nsmul_eq_mul]

theorem marked_cost (hB : 1 ≤ B)
    (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    (he : 0 ≤ e) (hw : 0 ≤ W) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hp : ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ e^4) (hm : t.moment k 1 (4*k) ≤ W^4)
    {i : t.I} (hi : i ∈ t.legs) :
    ∑ x ∈ t.atoms, testNorm k r
      (C (t.q x) * t.density x * ((t.leg x i).f - cut t k r C₀ δ x i)) ≤
      (k+1:ℝ)*(e*W*(2*B)^2) := by
  have hs' : ({i} : Finset t.I).insertNone ⊆ t.legs.insertNone := by
    rintro (_|a) ha
    · exact none_mem_insertNone
    · exact some_mem_insertNone.mpr ((singleton_subset_iff.mpr hi) (some_mem_insertNone.mp ha))
  have hh := partial_cost t hB hs (s := discarded t k r C₀ δ) (filter_subset _ _) he hw hp hm hs'
  rw [card_insertNone,card_singleton] at hh
  refine le_trans ?_ hh
  rw [discarded,sum_filter]
  refine sum_le_sum fun x hx => ?_
  have hx' := t.q_nonneg _ hx
  by_cases hf : cut t k r C₀ δ x i = (t.leg x i).f
  · rw [hf,sub_self,mul_zero,map_zero]
    split
    · exact mul_nonneg hx' (apply_nonneg ..)
    exact le_rfl
  have ht : cut t k r C₀ δ x i = 0 := either.resolve_left hf
  rw [ite_eq_left (show ∃ l ∈ t.legs, clip k r C₀ δ (t.leg x l).f ≠ (t.leg x l).f
    from ⟨i,hi,hf⟩),ht,sub_zero,mul_assoc,test_scale,abs_of_nonneg hx',prod_insertNone,
    prod_singleton]
  exact mul_le_mul_of_nonneg_left (TreeJet.norm_scale hr hu _ _) hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
