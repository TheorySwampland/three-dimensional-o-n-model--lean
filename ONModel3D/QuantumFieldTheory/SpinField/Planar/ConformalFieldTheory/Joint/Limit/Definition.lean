module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Pull

/-!
# Limits of the joint lattice words along one sequence of spacings

The words contain spins, bond currents and one fixed local tensor. A
limit kernel is analytic at distinct points and contains the limits of
all differences along moving centers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Compact (Matched)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : LocalTensor} {a : ℕ → Spacing} {G H : Mixed} {n : ℕ}

/-- G contains all separated limits of the joint words along the given
sequence of spacings. The lattice centers may move. -/
structure IsLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (U : LocalTensor) (a : ℕ → Spacing) (G : Mixed) : Prop where
  analytic : ∀ n (l : Fin n → Label) (y : Config 2 n), Function.Injective y →
    AnalyticAt ℝ (G n l) y
  converges : ∀ β : ℕ → ℕ, Tendsto β atTop atTop → ∀ n (l : Fin n → Label)
    (I : List (Fin n × Fin 3)), Difference.Converges (a ∘ β)
      (fun k => latticeCorrelation ν (observable z U) (a (β k)) l) I 1
      (partialDerivatives I (G n l))

theorem IsLimit.smooth (h : IsLimit ν z U a G) (l : Fin n → Label) :
    ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x} :=
  fun y hy => (h.analytic n l y hy).contDiffAt.contDiffWithinAt

theorem IsLimit.along (h : IsLimit ν z U a G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsLimit ν z U (a ∘ φ) G :=
  ⟨h.analytic, fun β hβ => h.converges (φ ∘ β) (hφ.comp hβ)⟩

/-- All differences match the partial derivatives at each fixed configuration. -/
theorem IsLimit.matched (h : IsLimit ν z U a G) (l : Fin n → Label) {y : Config 2 n}
    (hy : Function.Injective y) :
    Matched a (fun k => latticeCorrelation ν (observable z U) (a k) l) (G n l) y := by
  refine ⟨h.analytic n l y hy, fun I x hx => ?_⟩
  have ht := h.converges id tendsto_id n l I x y hy hx
  rwa [one_mul] at ht

/-- Values at moving centers determine the kernel at distinct points. -/
theorem IsLimit.tendsto (h : IsLimit ν z U a G) (l : Fin n → Label) {y : Config 2 n}
    (hy : Function.Injective y) {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => Stress.position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => latticeCorrelation ν (observable z U) (a k) l (x k)) atTop
      (𝓝 (G n l y)) := (h.matched l hy).limit [] x hx

/-- The partial derivatives are continuous at distinct points. -/
theorem IsLimit.continuous (h : IsLimit ν z U a G) (l : Fin n → Label)
    (I : List (Fin n × Fin 3)) {y : Config 2 n} (hy : Function.Injective y) :
    ContinuousAt (partialDerivatives I (G n l)) y :=
  (Stress.Fixed.Gap.Compact.analytic_derivatives (h.analytic n l y hy) I).continuousAt

/-- The words over the empty set of differences are limits at the cells. -/
theorem cells (ha : Vanishing a) (y : Config 2 n) :
    Tendsto (fun k => Stress.position (a k) ∘ (Scaling.Collision.cell (a k) ∘ y)) atTop (𝓝 y) :=
  Current.Lattice.Bound.tendsto_cell ha tendsto_const_nhds

/-- Kernels with the same lattice words agree at distinct points. -/
theorem IsLimit.unique (h : IsLimit ν z U a G) (h' : IsLimit ν z U a H) (ha : Vanishing a)
    (l : Fin n → Label) {y : Config 2 n} (hy : Function.Injective y) : G n l y = H n l y :=
  tendsto_nhds_unique (h.tendsto l hy (cells ha y)) (h'.tendsto l hy (cells ha y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
