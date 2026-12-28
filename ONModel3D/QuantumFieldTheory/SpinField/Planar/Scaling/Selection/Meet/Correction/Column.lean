module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Marginal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Recover the expectation of any bounded finite test from the
same signed law used for the words. The cost counts levels and
has no factor equal to the number of words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {q : Letters A} (Q : Sample B q) {S V : Finset Site} {D : ℝ}
    {f : (↥V → A) → ℝ}

theorem average (h : S ⊆ V) (hf : ∀ x, |f x| ≤ D) (x : ↥S → A) :
    |Q.average S x (B.expand V f)| ≤ D := by
  have he := Q.marginal h x (B.expand V f)
  simp_rw [Q.average_expand (show V ⊆ V from le_rfl)] at he
  have ht := Q.marginal h x B.one
  simp only [Q.average_one,mul_one] at ht
  apply le_of_mul_le_mul_left _ (Q.positive S x)
  rw [← abs_of_pos (Q.positive S x),← abs_mul,← he,abs_of_pos (Q.positive S x),← ht,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_pos (Q.positive V y)]
  exact mul_le_mul_of_nonneg_left (hf y) (Q.positive V y).le

variable (p : Letters A) (L : Exhaustion) {N n : ℕ}

theorem increment_zero (hn : N ≤ n) (f : (↥(L.box N) → A) → ℝ)
    (x : ↥(L.box (n+1)) → A) :
    (Q.tower p L).increment n x (B.expand (L.box N) f) = 0 := by
  change Q.average (L.box (n+1)) x _ - Q.average (L.box n)
    (Reading.project (L.increase (Nat.le_succ n)) x) _ = 0
  rw [Q.average_expand (L.increase (hn.trans (Nat.le_succ n))),Q.average_expand (L.increase hn)]
  exact sub_self _

theorem increment_bound (hn : n < N) {f : (↥(L.box N) → A) → ℝ}
    (hf : ∀ x, |f x| ≤ D) (x : ↥(L.box (n+1)) → A) :
    |(Q.tower p L).increment n x (B.expand (L.box N) f)| ≤ 2*D := by
  rw [two_mul]
  change |Q.average (L.box (n+1)) x (B.expand (L.box N) f) - Q.average (L.box n)
    (Reading.project (L.increase (Nat.le_succ n)) x) (B.expand (L.box N) f)| ≤ _
  exact (abs_sub _ _).trans (add_le_add (average Q (L.increase hn) hf _)
    (average Q (L.increase hn.le) hf _))

theorem full (f : (↥(L.box N) → A) → ℝ) :
    (Q.tower p L).full N (B.expand (L.box N) f) =
      (∑ x, entries p (L.box N) x * f x) - Q.law (B.expand (L.box N) f) := by
  rw [← Q.total_average (L.box N),← sum_sub_distrib]
  change (∑ x, (entries p (L.box N) x - entries q (L.box N) x) *
    Q.average (L.box N) x (B.expand (L.box N) f)) = _
  refine sum_congr rfl fun x _ => ?_
  rw [Q.average_expand (show L.box N ⊆ L.box N from le_rfl),sub_mul]
  rfl

variable {p L} {w : ℕ → ℝ} {C : ℝ}

def signed (H : (Q.tower p L).Control w C) := Q.law + H.correction

theorem bias (H : (Q.tower p L).Control w C) {f : (↥(L.box N) → A) → ℝ}
    (hf : ∀ x, |f x| ≤ D) (k : ℕ) :
    |signed Q H (B.expand (L.box N) f) - ∑ x, entries p (L.box N) x * f x| ≤
      2*3^k*(2*D) * ∑ n ∈ range N, ((Q.tower p L).law (n+1)).moment k := by
  have h := H.cylinder (B.expand (L.box N) f) (N := N)
    (fun _ hn x _ => increment_bound Q p L hn hf x)
    (fun _ hn x _ => increment_zero Q p L hn f x) k
  rw [full] at h
  rw [signed,_root_.add_apply]
  refine le_trans (le_of_eq ?_) h
  congr 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
