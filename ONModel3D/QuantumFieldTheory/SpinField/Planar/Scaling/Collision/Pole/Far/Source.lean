module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial

/-! The remote cluster gives a common reference value for the empty
stack. First control all moving choices of the surviving leg for large
radii, then refine the lattice at the fixed radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (Stage)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {R ε : ℝ}

theorem sum_close (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ {p : Stage → Site}, Moving p →
      |sum Δ (fun j => joined ν z Δ j r p) (fun j => Pole.pure ν z Δ j r) k -
        total Δ b k| ≤ ε :=
  sum_close_of Δ k (A := fun j => b (j+1)) (B := b)
    (fun j => joined_close h hg hb j) (tendsto_pure h hg hb) hε

theorem far_source (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (k : ℕ) (hR : |total Δ b k| ≤ R) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, Source ν z Δ (1/4) R 1 ε (r/2) (k+4)
      (replicate k tip) (replicate (k+1) (remote r)) (total Δ b k) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),sum_close h hg hb k (half_pos hε)] with r hr hs
  exact source_of_trial hr hR hε (fun hp => tendsto_trial h.toRegular hg k hr hp) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
