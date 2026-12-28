module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested

/-! Recenter a reading on the observed zero plane. Purification at
an earlier plane can be followed by any positive number of genuine
Gibbs steps without increasing the approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)

variable {h p r : ℕ} {hh : 1 ≤ h} {x : State} {δ ε : ℝ}
variable {X : Observable}

def recenter (p : ℕ) (X : Observable) : Observable :=
  X.comp (reindex (Positive.Transfer.move p).symm)

def read (p : ℕ) (X : Observable) : State := project0 (recenter p X)

theorem read_eq (p : ℕ) (X : Observable) : embed (read p X) = wave p X := by
  rw [← borel_wave]
  apply Lp.ext
  exact (Positive.Cross.Plane.agrees _).trans
    ((Positive.Disk.projected _).trans
      (borel_zero (IsBoundedObservable.of_continuous X.continuous) p).symm)

theorem read_bound (ht : Current.BoundedTwist) :
    ∃ D > (0:ℝ), ∀ r ≥ 2, ∀ p : ℕ, 8*r < p → ∀ X : Observable,
      DependsOn X (box r : Set Site) → ‖read p X‖ ≤ D * prediction X r := by
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  refine ⟨D,hD,fun r hr p hp X hx => ?_⟩
  have hb := IsBoundedObservable.of_continuous X.continuous
  rw [← embed.norm_map,read_eq,← borel_wave,borel_norm hb hx (by omega)]
  exact mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
    (by omega) hD (hd _ hr) hb hx hp

theorem advance (hx : DependsOn X (box r : Set Site)) (hp : r ≤ p) (k : ℕ) :
    read (p+k) X = (heat^k) (read p X) := by
  apply embed.injective
  rw [← transition_embed_pow,read_eq,read_eq,transition_pow (below_plane hx hp)]

theorem later (hx : DependsOn X (box r : Set Site)) (hp : r ≤ p) (k : ℕ)
    (y : State) :
    dist (wave (p+k) X) (embed ((heat^k) y)) ≤ ‖read p X-y‖ := by
  rw [← read_eq,advance hx hp,embed.isometry.dist_eq,← dist_eq_norm]
  exact Positive.heat_le Positive.Cross.Plane.contraction (read p X) y k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
