module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Pick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear.Word

/-! The loss is the direct entry with one copy of the marked window
on each side. Each copy contributes one real scaling factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (Stage)
open Replica.Free (Dose)

theorem loss_scale (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (i : ℕ) (v : Dose) (r : ℝ) :
    loss ν z c a i (r • v) = r ^ 2 * loss ν z c a i v := by
  rw [loss, loss, Lower.one_sum, Lower.one_sum]
  simp only [Cloud.sum_smul, Cloud.sum_const_mul, sq, mul_assoc]

theorem loss_bound {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    ∃ M : ℝ, ∀ᶠ p in sample Δ, |loss ν z c p.1.2 i (weighted Δ p)| ≤ M := by
  have he := (weighted_thin h.lower h.upper).edges h hg hu hc (weighted_unit h hg hu)
  obtain ⟨M,hM⟩ := he.entry_bound i 1 i 1
  refine ⟨M,hM.mono fun p hp => ?_⟩
  rw [Lower.direct, Descent.entry_front h.free] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
