module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach

/-! Bound a complete layer of attachments from the activity per
anchor. The extra exponential of the number of added cells is kept
to pay for all later layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset
open scoped Classical

open Real (exp)

namespace Letter

variable {I X : Type} {v : ℝ} {S R : Finset I} {E : I → Finset I}
    {w : I → ℝ} {n : I → ℕ}

/-- An attached object of size n has at most M n possible anchors
for its successors. The initial anchors are counted separately. -/
structure Anchored (S R : Finset I) (E : I → Finset I)
    (w : I → ℝ) (n : I → ℕ) (v p : ℝ) where
  X : Type
  sites : I → Finset X
  contact : I → Finset X
  start : Finset X
  roots : ∀ i ∈ S ∩ R, ∃ x ∈ start, x ∈ sites i
  next : ∀ i ∈ S, ∀ j ∈ E i, ∃ x ∈ contact i, x ∈ sites j
  inside : ∀ i ∈ S, E i ⊆ S
  budget : ∀ x, ∑ i ∈ S with x ∈ sites i, w i * exp (2*(n i:ℝ)) ≤ v
  capacity : ∀ i ∈ S, (contact i).card * v ≤ n i
  initial : start.card * v ≤ p

variable {p : ℝ}

theorem Anchored.charge (h : Anchored S R E w n v p) (hw : ∀ i, 0 ≤ w i)
    (B : Finset I) (hb : B ⊆ S) (T : Finset h.X)
    (ht : ∀ i ∈ B, ∃ x ∈ T, x ∈ h.sites i) :
    ∑ i ∈ B, w i * exp (2*(n i:ℝ)) ≤ T.card * v := by
  have hn (i : I) := mul_nonneg (hw i) (Real.exp_pos (2*(n i:ℝ))).le
  refine Reference.Gas.volume hn B T h.sites ht ?_
  intro x _
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hb)
    (fun i _ _ => hn i)).trans (h.budget x)

theorem Anchored.price (h : Anchored S R E w n v p) (hw : ∀ i, 0 ≤ w i) :
    (∑ V ∈ S.powerset with Attached E R V,
      (∏ i ∈ V, w i) * exp ((∑ i ∈ V, n i : ℕ) : ℝ)) ≤ exp p := by
  let u := fun i => w i * exp (n i)
  let b := fun i => w i * exp (2*(n i:ℝ))
  have hu (i : I) : 0 ≤ u i := mul_nonneg (hw _) (Real.exp_pos _).le
  have hb (i : I) : 0 ≤ b i := mul_nonneg (hw _) (Real.exp_pos _).le
  have ht (i : I) (hi : i ∈ S) : u i * exp (∑ j ∈ E i, b j) ≤ b i := by
    have hl := (h.charge hw _ (h.inside i hi) _ (h.next i hi)).trans (h.capacity i hi)
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (hu i)).trans_eq ?_
    unfold u
    rw [mul_assoc,← Real.exp_add]
    simp only [b,two_mul]
  have he := (h.charge hw _ inter_subset_left _ h.roots).trans h.initial
  refine le_trans ?_ ((attached_bound hu hb ht R).trans (Real.exp_le_exp.mpr he))
  unfold attached
  exact le_of_eq (sum_congr rfl fun t _ => by
    simp only [u,Nat.cast_sum,Real.exp_sum,prod_mul_distrib])

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
