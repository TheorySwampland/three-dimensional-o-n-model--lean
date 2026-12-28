module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Bayes
public import UniqueCFT.Lattice.Report.Local
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Erasing finitely many output letters by fresh independent
letters. Once those letters are integrated out, the resulting test
only reads their complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Finset
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Law A) (r : Law A) (J : Finset I) (g : (I → A) → ℝ) {κ : ℝ}

def fresh (y : I → A) := (Law.array fun _ : I => r).mean fun z => g (splice J z y)

theorem outside : Reads Jᶜ (fresh r J g) := by
  intro x y he
  refine congrArg (Law.array fun _ : I => r).mean (funext fun z => congrArg g ?_)
  funext i
  by_cases hi : i ∈ J
  · simp only [splice,ite_eq_left hi]
  simp only [splice,ite_eq_right hi,he i (mem_compl.mpr hi)]

def patch (i : I) := if i ∈ J then r else p i

theorem fresh_mean : (Law.array p).mean (fresh r J g) = (Law.array (patch p r J)).mean g := by
  have he := Law.swap_mean (S := Jᶜ) (p := p) (q := patch p r J)
    (fun i hi => (ite_eq_right (mem_compl.mp hi)).symm) (fun x => g x.2)
  rw [Law.pair_right,Law.pair_mean] at he
  rw [he]
  apply congrArg (Law.array p).mean
  funext y
  have hr : Reads J (fun z => g (splice J z y)) := by
    intro x x' hh
    refine congrArg g (funext fun i => ?_)
    by_cases hi : i ∈ J
    · simp only [splice,ite_eq_left hi,hh i hi]
    simp only [splice,ite_eq_right hi]
  rw [fresh,Law.array_local (q := patch p r J) hr (fun i hi => (ite_eq_left hi).symm)]
  refine congrArg (Law.array _).mean (funext fun x => congrArg g ?_)
  change splice J x y = splice Jᶜ y x
  funext i
  by_cases hi : i ∈ J <;> simp [splice,hi]

theorem patch_mass (hκ : 0 < κ) (hf : ∀ i a, κ ≤ (p i).mass a) (y : I → A) :
    κ ^ J.card * (Law.array (patch p r J)).mass y ≤ (Law.array p).mass y := by
  change κ ^ J.card * (∏ i, (patch p r J i).mass (y i)) ≤ ∏ i, (p i).mass (y i)
  rw [← prod_mul_prod_compl J (fun i => (patch p r J i).mass (y i)),
    ← prod_mul_prod_compl J (fun i => (p i).mass (y i)),← mul_assoc]
  have he : (∏ i ∈ Jᶜ, (patch p r J i).mass (y i)) = ∏ i ∈ Jᶜ, (p i).mass (y i) :=
    prod_congr rfl fun i hi => by rw [patch,ite_eq_right (mem_compl.mp hi)]
  rw [he,← prod_const,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => ((p i).positive _).le)
  exact prod_le_prod₀ (fun i _ => mul_nonneg hκ.le ((patch p r J i).positive _).le) fun i _ =>
    (mul_le_of_le_one_right hκ.le ((patch p r J i).le_one _)).trans (hf _ _)

theorem fresh_square (y : I → A) : fresh r J g y ^ 2 ≤ fresh r J (fun x => g x ^ 2) y := by
  let q := Law.array fun _ : I => r
  let f := fun z => g (splice J z y)
  have hz := q.mean_nonneg fun z => sq_nonneg (f z - q.mean f)
  rw [variance] at hz
  exact (sq _).le.trans ((sub_nonneg.mp hz).trans_eq
    (congrArg q.mean (funext fun z => (sq (f z)).symm)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
