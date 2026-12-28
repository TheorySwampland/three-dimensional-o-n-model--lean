module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum

/-! Trial convergence along any bounded moving insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter
open FirstZero.Return (Tail)
open Cloud (Stage points value atom)
open FirstZero.Orbit (stage cluster_le)
open Collision.Ring (factor)
open Pole (sum tip remote tendsto_sum disjoint_remote tip_bound cons_tip_bound)
open List (replicate)
open scoped Topology

variable {ν : Path} {z : UnitFn}

theorem Moving.tendsto_joined_at {U : Tail} {p : Stage → Site} {R : ℝ} (hp : Moving U p) (h : SeparatedBound ν z U)
    (Γ : Ring.Gauge) (j : ℕ) (hR : 2 ≤ R) :
    Tendsto (fun a : Stage => (Cloud.table (ν a.2) z a.2 (atom (p a) :: points (replicate j tip) a)
      (points (replicate (j+1) (remote R)) a)).re / Γ.radial R ^ (j+1))
      (stage U : Filter Stage) (𝓝 (joinedAt U ν z Γ j R p)) := by
  obtain ⟨x,hx,hP⟩ := hp.packet j
  exact (tendsto_coeff_on hP ((Cloud.packet_points _).mono (cluster_le U)) h
    (disjoint_remote (cons_tip_bound hx j) (j+1) hR)).div_const _

theorem tendsto_trial_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (k : ℕ) {R : ℝ} (hR : 2 ≤ R) {p : Stage → Site} (hp : Moving U p) :
    Tendsto (fun a : Stage => Pole.trialAt (ν a.2) z Γ k R p a) (stage U : Filter Stage)
      (𝓝 (Pole.normalRatio Γ R k * sum 0 (fun j => joinedAt U ν z Γ j R p) (fun j => pureAt U ν z Γ j R) k)) := by
  have hb (j : ℕ) : Tendsto (fun a : Stage =>
      value (ν a.2) z (points (replicate j tip)) (points (replicate j (remote R))) a / Γ.radial R ^ j)
      (stage U : Filter Stage) (𝓝 (pureAt U ν z Γ j R)) :=
    (tendsto_joint_on U h (disjoint_remote (tip_bound j) j hR)).div_const _
  exact ((tendsto_sum 0 k (fun j => Moving.tendsto_joined_at hp h Γ j hR) hb).const_mul
    (Pole.normalRatio Γ R k)).congr fun a =>
    (Return.Odd.trial_eq_at (h.free a.2) z Γ k (by linarith only [hR]) p a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
