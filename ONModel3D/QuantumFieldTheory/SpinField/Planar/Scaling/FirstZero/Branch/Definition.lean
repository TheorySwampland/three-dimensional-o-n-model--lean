module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Two complex parameters. The first follows the common radial
zero, the second perturbs one source. Holomorphy is tested along
arbitrary holomorphic curves of one variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter
open scoped Topology

abbrev Family := ℂ × ℂ → ℂ

structure Entire (F : Family) : Prop where
  continuous : Continuous F
  curve : ∀ {U : Set ℂ}, IsOpen U → ∀ {u v : ℂ → ℂ},
    DifferentiableOn ℂ u U → DifferentiableOn ℂ v U →
      DifferentiableOn ℂ (fun z => F (u z, v z)) U

def affine (f g : ℂ → ℂ) : Family := fun p => f p.1 + p.2 * g p.1

def jet (k : ℕ) (F : Family) : Family :=
  fun p => iteratedDeriv k (fun z => F (z, p.2)) p.1

def Meets (F G : Family) (z : ℂ) : Prop :=
  ∃ w u : ℕ → ℂ, Tendsto w atTop (𝓝 z) ∧ Tendsto u atTop (𝓝 0) ∧
    ∀ n, u n ≠ 0 ∧ F (w n, u n) = 0 ∧ G (w n, u n) = 0

def Graph (F : Family) (z : ℂ) (r d : ℝ) (s : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ s (Metric.ball z r) ∧
  ∀ w ∈ Metric.ball z r, ‖s w‖ ≤ d ∧ F (w, s w) = 0 ∧
    ∀ u : ℂ, ‖u‖ ≤ d → F (w, u) = 0 → u = s w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
end
