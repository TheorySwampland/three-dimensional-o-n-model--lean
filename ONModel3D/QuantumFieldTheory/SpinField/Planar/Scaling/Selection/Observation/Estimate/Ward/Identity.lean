module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Table

/-! # An exact finite identity for the unnormalized Ward error -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Equator.Trace
open Discrete (Window tensor diff moment vector by_parts)

/-- The displacements at the magnetic sites are prescribed on the
original integer lattice. The support box need only contain the velocity
and the marked sites, while its gradient is evaluated on the full mesh. -/
structure Rigid (a : Spacing) (W : Window n) (x : Fin n → Site) (D : Finset Site) : Prop where
  marked : ∀ i, x i ∈ D
  support : ∀ y ∉ D, ∀ j, W.v x j y = 0
  center : ∀ i j, W.v x j (x i) = a.val * (x i j : ℝ)
  flat : ∀ y, W.χ x y ≠ 1 → ∀ i j, delta i (W.v x j) y = 0

variable {W : Window n} {D : Finset Site}

theorem source_pair (hr : Rigid a W x D) :
    pair D (source ν l x) (W.v x) = 2 * a.val * velocity ν l x := by
  have he (k) : ∑ y ∈ D, W.v x k y * source ν l x k y =
      ∑ i, W.v x k (x i) * jump ν l x i k := by
    simp only [source,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem (x i) (hr.marked i)]
    · simp [spike]
    intro y _ hy
    simp [spike,hy]
  rw [pair,Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [velocity,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hr.center,displacement,jump]
  ring

theorem gradient_eq (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hr : Rigid a W x D) :
    Tail.gradient ν a U l W x = -a.val ^ 3 *
      ∑ y ∈ D, ∑ j, W.v x j y * moment ν l x (vector a U j) y := by
  have hf (j) : (Function.support (W.v x j)).Finite :=
    D.finite_toSet.subset fun y hy => by_contra fun h => hy (hr.support y h j)
  have hw (y) : W.χ x y * (∑ j, ∑ i, diff a i (W.v x j) y *
      moment ν l x (tensor a U i j) y) =
       ∑ j, ∑ i, diff a i (W.v x j) y * moment ν l x (tensor a U i j) y := by
    by_cases h : W.χ x y = 1
    · rw [h,one_mul]
    have he (i j) : diff a i (W.v x j) y = 0 := by
      change a.val⁻¹ / 2 * delta i (W.v x j) y = 0
      rw [hr.flat y h,mul_zero]
    simp only [he,zero_mul,Finset.sum_const_zero,mul_zero]
  rw [Tail.gradient_eq,tsum_congr hw,(by_parts l x a U hν hU _ hf).tsum_eq,
    mul_neg,neg_mul]
  congr 2
  exact tsum_eq_sum fun y hy => by simp [hr.support y hy]

theorem flux_pair (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hr : Rigid a W x D) :
    pair D (Difference.flux (correlation ν U l x)) (W.v x) =
      -(2 * a.val * Tail.gradient ν a U l W x) := by
  rw [gradient_eq hν hU hr,pair,neg_mul,mul_neg,neg_neg]
  simp only [flux_eq hν hU a,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem identity (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hr : Rigid a W x D) :
    2 * a.val * (velocity ν l x - Tail.gradient ν a U l W x) =
      pair D (force ν U l x) (W.v x) := by
  rw [mul_sub,← source_pair hr,sub_eq_add_neg,← flux_pair hν hU hr]
  simp only [force,pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
