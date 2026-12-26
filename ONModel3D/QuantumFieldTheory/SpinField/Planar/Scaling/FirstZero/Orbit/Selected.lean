module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Zero

/-! A returning pair of clusters is tested at separated actual
positions. At each fixed order the relative tolerance is chosen before
the next return. No higher-order dilation law is imposed on the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (factor)
open scoped Topology

def Returns (U : Tail) (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ : ℝ) (L : Filter ℝ) :=
  ∀ (k : ℕ) {x y : Point 2}, x ≠ y → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in L, ∀ P N : Fin k → Point 2,
      (List.ofFn P ++ List.ofFn N).Nodup →
      (∀ i, dist (P i) (r • x) < r * δ) → (∀ i, dist (N i) (r • y) < r * δ) →
      |list U ν z (List.ofFn P) (List.ofFn N) - factor Δ r ^ k * reading μ k x y| ≤
        factor Δ r ^ k * ε

structure Selected (ν : State) (S : LatticeFamily) (z : UnitFn)
    (μ : FieldLaw 2) (Δ : ℝ) (q : Cycle) : Prop extends Sample ν S z μ Δ q.main where
  strict : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant μ e f < 0
  inner : Returns q.main ν z μ Δ (q.radial : Filter ℝ)
  outer : Returns q.main ν z μ Δ q.far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
