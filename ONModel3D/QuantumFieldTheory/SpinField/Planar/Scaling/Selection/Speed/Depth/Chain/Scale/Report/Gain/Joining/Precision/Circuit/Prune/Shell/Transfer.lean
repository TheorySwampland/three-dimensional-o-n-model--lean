module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Earlier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Increase the mesh density for a prescribed volume coefficient, leaving the decay power fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale probeAt gain theta)
open Shield.Lattice.Scene (maskAt)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)
open Shield.Raw (Weight Draw hits Evidence)
open Shield.Raw.Gate (Bundle)
open Shield.Frontier (reading moment)
open Shield.Cascade.Placement (rate shell)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Real (exp)
open Chain.Scale.Report.Gain

variable [Fintype I] {ℓ : ℕ} {σ : Sensor L}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (Stage (Word B m × U))} {b₀ : U → B}
    {g : Menu ν m s.length η χ c₀} {i j : Position d} {c : Chart m n H t p d}
    {μ ϱ : Weight L.region (L.State B U)}

structure Scheme.Budget {N : ℕ} {g : Menu ν m N η χ c₀}
    (h : Scheme g H t θ) (P₁ α : ℝ) : Prop where
  positive : 0 < α
  small : α ≤ 1
  original : h.Allows P₁
  raised : h.Allows (P₁/α)

theorem scheme_budget {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N : ℕ} {η χ c₀ : ℝ} (g : Menu ν m N η χ c₀)
    (ht : 100 ≤ t) (hθ : 0 < θ)
    {P₁ α : ℝ} (hP : 24 ≤ P₁) (hα : 0 < α) (hα' : α ≤ 1)
    (hθ' : θ ≤ t^(-(P₁/α))) :
    ∃ H, ∃ sc : Scheme g H t θ, sc.Budget P₁ α := by
  have hp : P₁ ≤ P₁/α := (le_div_iff₀ hα).mpr
    (mul_le_of_le_one_right (by linarith only [hP]) hα')
  obtain ⟨H,sc,hs⟩ := scheme_for g ht hθ (hP.trans hp) hθ'
  have ht₁ : 1 ≤ t := by linarith only [ht]
  exact ⟨H,sc,hα,hα',⟨fun v hv =>
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.log_nonneg ht₁)) sc.positive.le) (hs.1 v hv),
      hθ'.trans (Real.rpow_le_rpow_of_exponent_le ht₁ (neg_le_neg hp))⟩,hs⟩

namespace Chart

variable [Nonempty B] [Nonempty U]

namespace Trails

variable (a : c.Trails s b₀ g ℓ k i₀ σ μ ϱ)

variable {P₁ α : ℝ}

set_option maxHeartbeats 1200000 in
theorem buffered_raw [IsProbabilityMeasure μ.law] (h : Scheme g H t θ) (hP : h.Budget P₁ α)
    (hp : Buffered p d t) (S : Finset (Position d)) :
    moment μ.law (fun i => (a.bundle i).score) S ≤
      exp (charge p d t α) * (t^(-P₁))^S.card := by
  have ht : 0 < t := (by norm_num : (0:ℝ) < 100).trans_le h.large
  have hk : k < rawLevel k i₀ c.top := by unfold rawLevel; omega
  refine MeshScale.unweighted (u := ruler m n k i₀) (P₁ := P₁) (d := g.d) (B := a.bundle)
    (q := gain g.R g.s) g.step hk (hp.gaps h.large) (div_pos h.positive hP.positive) ht
    (charge_nonneg p d (by linarith only [h.large]) hP.positive.le)
    ?_ ?_ (fun _ => rfl) (a.total_at h hP.original)
    (fun _ hb => a.stable hb) S
  · intro V hv
    exact (h.allowance h.large c k i₀ L V hv).trans
      (Shield.Cascade.Placement.charge_bound p d h.large hP.positive hP.small h.positive)
  intro i
  rw [show h.C / α * (P₁ * log t) = h.C * (P₁ / α * log t) by ring]
  exact a.represents_at h hP.raised i

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
