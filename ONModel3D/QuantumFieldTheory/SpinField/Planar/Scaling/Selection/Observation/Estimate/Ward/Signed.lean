module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Work

/-! # Signed circulation sums for the two finite Ward tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Discrete (Window)
open Discrete.Cover (Layout cut)

variable {m M : ℕ} {H : (Fin n → Site) → ℕ} {W : Window n}
    {X : Finset (Fin n → Site)} {w : (Fin n → Site) → ℝ}

/-- Sum over the magnetic tuples before taking any absolute value.
The radius may depend on the tuple, including both reference points. -/
def tested (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Discrete.Raw)
    (l : Fin n → Fin 2) (w : (Fin n → Site) → ℝ) (H : (Fin n → Site) → ℕ)
    (k : Fin n) (i j : Fin 3) (y : Site) : ℝ :=
  ∑' x, w x * (potential a (H x) (x k) i j y * circulation ν U l x i j y)

def total (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Discrete.Raw)
    (l : Fin n → Fin 2) (w : (Fin n → Site) → ℝ)
    (H : (Fin n → Site) → ℕ) (M : ℕ) : ℝ :=
  ∑ k, ∑ i, ∑ j, ∑ y ∈ box M, tested ν a U l w H k i j y

theorem tested_eq (a : Spacing) (l : Fin n → Fin 2) (U : Discrete.Raw)
    (hw : ∀ x, w x ≠ 0 → x ∈ X) (H : (Fin n → Site) → ℕ)
    (k : Fin n) (i j : Fin 3) (y : Site) :
    tested ν a U l w H k i j y =
      ∑ x ∈ X, w x * (potential a (H x) (x k) i j y * circulation ν U l x i j y) := by
  apply tsum_eq_sum
  intro x hx
  rw [not_not.mp (mt (hw x) hx),zero_mul]

theorem weighted (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hw : ∀ x, w x ≠ 0 → x ∈ X)
    (h : ∀ x ∈ X, Layout m (H x) M x)
    (hc : ∀ x ∈ X, W.χ x = cut m M x) (hv : ∀ x ∈ X, W.v x = flow a (H x) x)
    (l : Fin n → Fin 2) :
    2 * a.val * (∑ x ∈ X, w x * (velocity ν l x - Tail.gradient ν a U l W x)) =
      total ν a U l w H M := by
  let f (x : Fin n → Site) k i j y :=
    potential a (H x) (x k) i j y * circulation ν U l x i j y
  calc
    _ = ∑ x ∈ X, w x * (∑ k, ∑ i, ∑ j, ∑ y ∈ box M, f x k i j y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_left_comm,variation_eq hν hU (h x hx) (hc x hx) (hv x hx)]
    _ = _ := by
      simp only [total,tested_eq a l U hw,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
