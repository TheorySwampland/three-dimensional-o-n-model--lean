module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Limit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum

/-! At a fixed remote radius the moving leg stays with its own packet.
The second copy consists of two fixed clusters and uses the same
ultrafilter for every multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter
open Cloud (Stage cluster points value)
open Collision.Ring (factor)
open List (replicate)
open scoped Topology

theorem tendsto_trial {ν : State} {z : UnitFn} {Δ : ℝ} (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (k : ℕ) {R : ℝ} (hR : 2 ≤ R)
    {p : Stage → Site} (hp : Moving p) :
    Tendsto (trial ν z Δ k R p) (cluster : Filter Stage)
      (𝓝 (sum Δ (fun j => joined ν z Δ j R p) (fun j => Pole.pure ν z Δ j R) k)) := by
  have hb (j : ℕ) : Tendsto (fun a =>
      value ν z (points (replicate j tip)) (points (replicate j (remote R))) a / factor Δ R ^ j)
      (cluster : Filter Stage) (𝓝 (Pole.pure ν z Δ j R)) :=
    (Cloud.tendsto_joint h hg (disjoint_remote (tip_bound j) j hR)).div_const _
  exact (tendsto_sum Δ k (fun j => hp.tendsto_joined h hg j hR) hb).congr fun a =>
    (trial_eq h.free z Δ k (by linarith only [hR]) p a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
