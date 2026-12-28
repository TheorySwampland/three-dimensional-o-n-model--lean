module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Likelihood
public import Mathlib.Analysis.Matrix.Order

/-!
# Positive semidefinite second variation of the white likelihood
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

open Matrix

/-- The power is d+2. The scalar entries here are unnormalized
moments under the likelihood. -/
def form (d p u v k : ℝ) :=
  k^2 + 2*d*(u*v/p)*k + d*(d-1)/2 * (u*v/p)^2

theorem form_split (d p u v k : ℝ) :
    form d p u v k = (k - u*v/p)^2 + 2*(d+1)*(u*v/p)*(k-u*v/p) +
      (d+1)*(d+2)/2 * (u*v/p)^2 := by
  unfold form
  ring

theorem form_unit (d p v : ℝ) (hp : 0 < p) :
    form d p p v v = (d+1)*(d+2)/2 * v^2 := by
  rw [form_split,mul_div_cancel_left₀ _ hp.ne']
  ring

def centered (p : ℝ) (u : Table I) (M : Matrix I I ℝ) :=
  Matrix.of fun i j => M i j - u i*u j/p

theorem form_sum {d p : ℝ} {M : Matrix I I ℝ} {u : Table I}
    (hd : -1 ≤ d) (hp : 0 < p) (h : (centered p u M).PosSemidef) (b : Table I) :
    0 ≤ ∑ i, b i * ∑ j, b j * form d p (u i) (u j) (M i j) := by
  have hh := (h.hadamard h).dotProduct_mulVec_nonneg b
  have hs := h.dotProduct_mulVec_nonneg (fun i => b i * u i)
  rw [star_trivial] at hh hs
  have hd' : 0 ≤ d+1 := by linarith
  have hd'' : 0 ≤ d+2 := by linarith
  have hz := add_nonneg
    (add_nonneg hh (mul_nonneg (show 0 ≤ 2*(d+1)/p by positivity) hs))
    (mul_nonneg (show 0 ≤ (d+1)*(d+2)/2/p^2 by positivity)
      (sq_nonneg (∑ i, b i * (u i)^2)))
  refine hz.trans_eq ?_
  simp only [dotProduct,mulVec,hadamard_apply,centered,Matrix.of_apply]
  rw [sq (∑ i, b i * (u i)^2)]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_split]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
