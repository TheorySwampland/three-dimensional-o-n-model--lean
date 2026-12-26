module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average
public import Mathlib.Data.Nat.Choose.Sum

/-! Only the positive source varies. Expanding its power inside the
integral groups the magnetic words by their total positive charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision MeasureTheory
open List (replicate)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open scoped ComplexConjugate

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

theorem vary_first (A : Source) (f : RealTest) (t : ℝ) :
    vary A f t 0 = A 0 + t • f := rfl

theorem vary_second (A : Source) (f : RealTest) (t : ℝ) :
    vary A f t 1 = A 1 := by
  change A 1 + t • (0 : RealTest) = A 1
  rw [smul_zero, add_zero]

theorem valid_vary (ha : Valid A) (hf : Window f) {t : ℝ} (ht : 0 ≤ t) :
    Valid (vary A f t) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [vary_first]
    exact ⟨(ha 0).1.add (hf.1.smul_left (f := fun _ => t)),
      fun x => add_nonneg ((ha 0).2 x) (mul_nonneg ht (hf.2 x))⟩
  · rw [Subsingleton.elim j 0]
    change Window (vary A f t 1)
    rw [vary_second]
    exact ha 1

theorem vary_moment (hm : RegularLaw μ) (A : Source) (f : RealTest) (t : ℝ) (n : ℕ) :
    moment μ (replicate n (vary A f t 0)) (replicate n (vary A f t 1)) =
      ∑ jk ∈ antidiagonal n,
        ((n.choose jk.1 : ℂ) * (t : ℂ)^jk.2) * word μ A f jk.1 jk.2 := by
  let F (jk : ℕ × ℕ) (ω : Field 2) :=
    magnetic ω (A 0)^jk.1 * magnetic ω f^jk.2 * conj (magnetic ω (A 1)^(jk.1+jk.2))
  have hi (jk : ℕ × ℕ) : Integrable (F jk) μ.toMeasure := by
    simpa only [F, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      using integrable_word hm.products (replicate jk.1 (A 0) ++ replicate jk.2 f)
        (replicate (jk.1+jk.2) (A 1))
  have he (ω : Field 2) :
      magnetic ω (A 0 + t • f)^n * conj (magnetic ω (A 1)^n) =
        ∑ jk ∈ antidiagonal n, ((n.choose jk.1 : ℂ) * (t : ℂ)^jk.2) * F jk ω := by
    rw [magnetic_add, magnetic_smul_test, (Commute.all _ _).add_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun jk hjk => ?_
    unfold F
    rw [nsmul_eq_mul, mul_pow, mem_antidiagonal.mp hjk]
    ring
  rw [vary_first, vary_second, moment]
  simp only [List.map_replicate, List.prod_replicate, he]
  rw [integral_finsetSum _ (fun jk _ => (hi jk).const_mul _)]
  simp only [integral_const_mul, word, moment, F, List.map_append, List.prod_append,
    List.map_replicate, List.prod_replicate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
