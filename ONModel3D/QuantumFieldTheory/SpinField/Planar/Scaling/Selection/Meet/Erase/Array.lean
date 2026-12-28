module

public import UniqueCFT.Lattice.Report.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential forgetting of a single change along a private tree.
A common probability floor replaces a separate Lipschitz hypothesis
on the local rule. The signed remainder is integrated against the
unmodified product on the other sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open UniqueCFT.Report Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    {p q : I → Law A} {i : I} {κ δ : ℝ}

theorem dominate (h : ∀ j, j ≠ i → p j = q j)
    (hi : ∀ a, κ * (q i).mass a ≤ (p i).mass a) (x : I → A) :
    κ * (Law.array q).mass x ≤ (Law.array p).mass x := by
  change κ * (∏ j, (q j).mass (x j)) ≤ ∏ j, (p j).mass (x j)
  rw [← mul_prod_erase _ (fun j => (q j).mass (x j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => (p j).mass (x j)) (mem_univ i),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hi (x i))
    (prod_nonneg fun j _ => ((q j).positive _).le)).trans_eq ?_
  exact congrArg ((p i).mass (x i) * ·) (prod_congr rfl fun j hj => by
    rw [h j (mem_erase.mp hj).1])

def gap (i : I) (δ : ℝ) (f : (I → A) → ℝ) (z : (I → A) × (I → A)) :=
  (1+δ) * f (splice (univ.erase i) z.1 z.2) - f z.1

theorem gap_mean (h : ∀ j, j ≠ i → p j = q j) (δ : ℝ) (f : (I → A) → ℝ) :
    ((Law.array p).pair (Law.array q)).mean (gap i δ f) =
      (1+δ) * (Law.array q).mean f - (Law.array p).mean f := by
  have he := Law.swap_mean (S := univ.erase i) (p := p) (q := q)
    (fun j hj => h j (mem_erase.mp hj).1) (fun z => f z.2)
  rw [Law.pair_right] at he
  unfold gap
  rw [Law.mean_sub,Law.mean_const_mul,Law.pair_left]
  exact congrArg (fun x => (1+δ)*x - (Law.array p).mean f) he.symm

/-- Contract a relative one-coordinate oscillation by 1−κ. The
number of other letters does not enter this estimate. -/
theorem contract (h : ∀ j, j ≠ i → p j = q j)
    (hi : ∀ a, κ * (q i).mass a ≤ (p i).mass a) {f : (I → A) → ℝ}
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x ≤ (1+δ)*f y) :
    (Law.array p).mean f ≤ (1 + (1-κ)*δ) * (Law.array q).mean f := by
  have hg (z : (I → A) × (I → A)) : 0 ≤ gap i δ f z := by
    apply sub_nonneg.mpr
    exact hf _ _ fun j hj => (ite_eq_left (mem_erase.mpr ⟨hj,mem_univ j⟩)).symm
  have he : κ * ((Law.array q).pair (Law.array q)).mean (gap i δ f) ≤
      ((Law.array p).pair (Law.array q)).mean (gap i δ f) := by
    rw [Law.mean,mul_sum,Law.mean]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hg z)
    change κ * ((Law.array q).mass z.1 * (Law.array q).mass z.2) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dominate h hi z.1) ((Law.array q).positive z.2).le
  rw [gap_mean (fun _ _ => rfl),gap_mean h] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
