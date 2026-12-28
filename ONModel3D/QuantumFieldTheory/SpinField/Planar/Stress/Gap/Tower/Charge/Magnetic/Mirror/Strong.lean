module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Double

/-!
# Convergence in the reflection seminorm

One fixed tensor is replaced on the positive side by a finite
combination of spin pairs. The ordinary point splitting gives the
cross term. Simultaneous splitting on both sides gives the square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open Insertion.Radial (Index color dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ b t : ℝ}
    {m k : ℕ} {x : Point 2} {y : Config 2 m} {s : Fin 3 × Fin 3}

namespace Basis

variable (g : Geometry H σ τ ρ) (hk : Known H σ τ (Multiple.kernel ν z Δ b))
    {l : Fin m → Tag} (hl : ok σ τ (Fin.cons (.inr s) l))

def vector (Δ b : ℝ) (s : Fin 3 × Fin 3) (l : Fin m → Tag)
    (x : Point 2) (y : Config 2 m) (t : ℝ) : g.Space := by
  classical
  exact if h : Ready ρ x y t then
    ∑ i : Index, Insertion.Radial.coefficient Δ b t (Insertion.pair s) i •
      g.point (branch σ τ l h i)
    else 0

theorem vector_eq (Δ b : ℝ) (s : Fin 3 × Fin 3) (l : Fin m → Tag) (ht : Ready ρ x y t) :
    vector g Δ b s l x y t =
      ∑ i : Index, Insertion.Radial.coefficient Δ b t (Insertion.pair s) i •
        g.point (branch σ τ l ht i) := by
  rw [vector, dite_eq_left ht]

include hk hl in
theorem cross_eq (hy : Above ρ (Fin.cons x y)) (ht : Ready ρ x y t) :
    ⟪vector g Δ b s l x y t, g.point (head σ τ s l hy)⟫ =
      (tensorSign s * tailSign l) *
        splitStress (Multiple.kernel ν z Δ b) Δ b t (Insertion.pair s) x
          (marked s (tailLabels l)) (Fin.cons (reflect ρ x) (tailPoints ρ y)) := by
  rw [vector_eq _ _ _ _ _ ht, sum_inner, Multiple.split_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, g.inner_point, cross_gram hk hl hy ht, mul_left_comm]
  rfl

private theorem fold {I : Type} [Fintype I] (c : I → ℝ) (A D : ℝ) (R P : I → I → ℝ)
    (hr : ∀ i, ∑ j, c j * R i j = D * ∑ j, c j * P j i) :
    ∑ i, ∑ j, c i * c j * (A * R i j) =
      D * A * ∑ j, ∑ i, c j * c i * P j i := by
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = c i * A * ∑ j, c j * R i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hr]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

include hk hl in
theorem square_eq (ht : Ready ρ x y t) :
    ⟪vector g Δ b s l x y t, vector g Δ b s l x y t⟫ =
      (tensorSign s * tailSign l) * ∑ i : Index, ∑ j : Index,
        Insertion.Radial.coefficient Δ b t (Insertion.pair s) i *
        Insertion.Radial.coefficient Δ b t (Insertion.pair s) j *
        Multiple.kernel ν z Δ b (m+m+4) (colors i (colors j (tailLabels l)))
          (Multiple.pair t (reflect ρ x,Multiple.pair t (x,tailPoints ρ y) j) i) := by
  rw [vector_eq _ _ _ _ _ ht, g.inner_sums]
  simp only [branch_gram hk hl ht]
  refine fold _ _ _ _ _ ?_
  intro i
  exact pairing_reflected ν z Δ b t ρ s x (colors i (tailLabels l))
    (Multiple.pair t (x,tailPoints ρ y) i)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)

include hν hS h ht hk hl in
theorem strong (hy : Above ρ (Fin.cons x y)) :
    Tendsto (vector g Δ b s l x y) (𝓝[>] 0) (𝓝 (g.point (head σ τ s l hy))) := by
  let p := head σ τ s l hy
  let v := vector g Δ b s l x y
  have h₁ : Tendsto (fun t => ⟪v t, g.point p⟫) (𝓝[>] 0) (𝓝 (gram H p p)) := by
    rw [show gram H p p = _ from head_gram hk hl hy (Or.inl ⟨rfl,rfl⟩)]
    have hu := Multiple.kernel_splitting hν hS h ht b _
      (marked s (tailLabels l)) _ x (separate hy).1 _ (Insertion.pair_symm s)
    refine (hu.const_mul (tensorSign s * tailSign l)).congr' ?_
    filter_upwards [ready hy] with t hready
    exact (cross_eq g hk hl hy hready).symm
  have h₂ : Tendsto (fun t => ⟪v t,v t⟫) (𝓝[>] 0) (𝓝 (gram H p p)) := by
    rw [show gram H p p = _ from head_gram hk hl hy (Or.inr ⟨rfl,rfl⟩)]
    have hu := Double.tendsto hν hS h ht b (Insertion.pair_symm s) (Insertion.pair_symm s)
      (tailLabels l) (separate hy).2
    refine (hu.const_mul (tensorSign s * tailSign l)).congr' ?_
    filter_upwards [ready hy] with t hready
    exact (square_eq g hk hl hready).symm
  have h₀ : Tendsto (fun t => ‖v t - g.point p‖ ^ 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := ((h₂.sub h₁).sub h₁).add_const (gram H p p)
    rw [sub_self, sub_add_cancel] at he
    refine he.congr fun t => ?_
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (v t) (g.point p), g.inner_point]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h₀.sqrt

end Basis

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
