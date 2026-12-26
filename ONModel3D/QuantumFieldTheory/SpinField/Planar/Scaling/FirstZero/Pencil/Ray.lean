module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Ray.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Series.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Group the absolutely summable two-source series by total degree.
The binomial multiplicity changes the two equal factorials into one
factorial for each positive window and one for the full negative word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

private theorem ratio_factorial {j k n : ℕ} (he : j+k = n) :
    (n.choose j : ℂ) / (n.factorial : ℂ)^2 =
      1 / ((j.factorial : ℂ) * k.factorial * n.factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n)
  rw [show n-j = k by omega] at h
  have hc : (n.choose j : ℂ) * j.factorial * k.factorial = n.factorial := by exact_mod_cast h
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_eq_div_iff (pow_ne_zero 2 (hn n)) (mul_ne_zero (mul_ne_zero (hn j) (hn k)) (hn n)),
    ← mul_assoc, ← mul_assoc, hc, one_mul, sq]

theorem ray_degree (hm : RegularLaw μ) (A : Source) (f : RealTest) (t : ℝ) (w : ℂ) (n : ℕ) :
    ∑ jk ∈ antidiagonal n, term (coeff μ A f) (w, (t : ℂ)*w) jk =
      coefficient μ (vary A f t) n * w^n := by
  rw [coefficient, vary_moment hm, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j,k⟩ hjk
  have he : j+k = n := mem_antidiagonal.mp hjk
  dsimp only [term, coeff]
  rw [mul_pow, he]
  calc
    _ = 1 / ((j.factorial : ℂ) * k.factorial * n.factorial) *
        ((t : ℂ)^k * word μ A f j k) * w^n := by
      rw [← he, pow_add]
      ring
    _ = _ := by rw [← ratio_factorial he]; ring

private theorem grouped {F : ℕ × ℕ → ℂ} (hs : Summable F) :
    HasSum (fun n : ℕ => ∑ jk ∈ antidiagonal n, F jk) (∑' jk, F jk) := by
  have hh := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hs.hasSum
  refine hh.sigma fun n => ?_
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

theorem ray_eq (hm : RegularLaw μ) (ha : Valid A) (hf : Window f) {t : ℝ}
    (ht : 0 ≤ t) (w : ℂ) :
    ray (value (coeff μ A f)) (w, (t : ℂ)) = series μ (vary A f t) w := by
  let C := max (price μ (A 0) (A 1)) (price μ f (A 1))
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have hb : Bound (coeff μ A f) C := coeff_bound hm ha hf (le_max_left ..) (le_max_right ..)
  have hs := grouped (hb.summable hC (w, (t : ℂ)*w))
  exact hs.unique ((series_hasSum hm (valid_vary ha hf ht) w).congr_fun (ray_degree hm A f t w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
