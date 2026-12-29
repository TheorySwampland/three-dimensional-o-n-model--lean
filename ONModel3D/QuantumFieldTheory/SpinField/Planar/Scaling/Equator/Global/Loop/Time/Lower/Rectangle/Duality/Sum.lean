module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic

/-! The four filter sums commute with the finite column sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Finset
open Light.Slab.Cancellation (offsets mem_offsets)

/-- The two conjugated coefficients occur in the middle of the four folded time slots. -/
def weightedSum (m : ℕ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (F : ℤ → ℤ → ℤ → ℤ → ℂ) : ℂ :=
  ∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
    (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) * p (Pi.single t 1)) *
      F j r s t

theorem weightedSum_congr {m : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ} {F G : ℤ → ℤ → ℤ → ℤ → ℂ}
    (h : ∀ j r s t : ℤ, j.natAbs ≤ 100*m → r.natAbs ≤ 100*m →
      s.natAbs ≤ 100*m → t.natAbs ≤ 100*m → F j r s t = G j r s t) :
    weightedSum m p F = weightedSum m p G := by
  unfold weightedSum
  exact sum_congr rfl fun j hj => sum_congr rfl fun r hr =>
    sum_congr rfl fun s hs => sum_congr rfl fun t ht =>
      congrArg (_ * ·) (h j r s t (mem_offsets.mp hj) (mem_offsets.mp hr)
        (mem_offsets.mp hs) (mem_offsets.mp ht))

theorem weightedSum_sum {U : Type*} (m : ℕ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (A : Finset U)
    (F : U → ℤ → ℤ → ℤ → ℤ → ℂ) :
    weightedSum m p (fun j r s t => ∑ u ∈ A, F u j r s t) =
      ∑ u ∈ A, weightedSum m p (F u) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,weightedSum,mul_zero,sum_const_zero]
  | @insert a A ha ih =>
    simp only [sum_insert ha,weightedSum,mul_add,sum_add_distrib]
    exact congrArg (weightedSum m p (F a) + ·) ih

theorem weightedSum_const_mul (m : ℕ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (c : ℂ)
    (F : ℤ → ℤ → ℤ → ℤ → ℂ) :
    weightedSum m p (fun j r s t => c * F j r s t) = c * weightedSum m p F := by
  simp only [weightedSum,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Move the four time sums through the weighted row and column sums. -/
theorem weightedSum_rows {S U : Type*} [Fintype S] [Fintype U]
    (m : ℕ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (w : S → ℝ) (f : S → S → U → ℝ)
    (F : ℤ → ℤ → ℤ → ℤ → U → ℂ) :
    weightedSum m p (fun j r s t => ∑ x : S, ∑ y : S,
      ((w x*w y : ℝ) : ℂ) * ∑ u : U, (f x y u : ℂ) * F j r s t u) =
    ∑ x : S, ∑ y : S, ((w x*w y : ℝ) : ℂ) *
      ∑ u : U, (f x y u : ℂ) * weightedSum m p (fun j r s t => F j r s t u) := by
  rw [weightedSum_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [weightedSum_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [weightedSum_const_mul,weightedSum_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun u _ => weightedSum_const_mul m p _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
