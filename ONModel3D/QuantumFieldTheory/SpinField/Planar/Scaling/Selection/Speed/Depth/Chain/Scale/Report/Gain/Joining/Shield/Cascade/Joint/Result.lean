module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Source

/-! All shifted products and all one-sided reflections in a finite system have one lattice realization for the prescribed normalized cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Division (UnitTest)
open Finset
variable {c : Strip T} {n j k : ℕ}

namespace Joint

variable {v : Fin m → Strip T} {x : Fin m → Point 2}
    (W : ∀ i, Draw μ (v i))

variable {u : ℕ → ℕ}

def realize (hS : IsRawField S) (ha : Vanishing a) (hμ : Stress.ConformalLaw μ Δ)
    (hu : Tendsto u atTop atTop) (hv : ∀ n, Match W S z ν x n (a (u n)))
    (i : Fin m) : Realization ν μ (v i) where
  scale n j := extent (a (u n)) ((v i).radius j)
  probe n := (W i).probe S z (a (u n)) n
  large j _ := (large ha _).comp hu
  growth j hj := hu.eventually (growth ha ((v i).growth j hj))
  localize j hj := .of_forall fun n => (W i).local_sample hS _ _ n hj
  mean j hj := limit_of_error (fun n => (hv n).first i j hj) ((W i).tracks j hj).mean
  reflected j hj := by
    refine ⟨reflect ((v i).radius j).val,⟨reflected_law hμ _,reflected_twice _,
      fun _ hf => hf.comp (reflected_info _)⟩,?_⟩
    exact limit_of_error (fun n => (hv n).double i j hj) ((W i).mirror_limit hμ hj)

theorem realize_all (hS : IsRawField S) (ha : Vanishing a) (hμ : Stress.ConformalLaw μ Δ)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    (hv : Pairwise fun i j => 30 * (((v i).radius (last (v i))).val +
      ((v j).radius (last (v j))).val) < Critical.Interaction.radius (x i-x j)) :
    Nonempty (Joint ν μ v (value μ v x)) := by
  let w i := draw μ (v i)
  obtain ⟨u,hu,he⟩ := diagonal w hS ha hl x
  refine ⟨realize w hS ha hμ hu he,fun n i => snap (a (u n)) (x i),?_,?_⟩
  · exact hu.eventually (mesh_apart (x := x) (r := fun i => (v i).radius (last (v i))) ha hv)
  exact limit_of_error (fun n => (he n).full) (total_limit w hμ x)

end Joint

open Equator.Rigid (normalizedLaw)

theorem joint (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {v : Fin m → Strip T} {x : Fin m → Point 2}
    (hv : Pairwise fun i j => 30 * (((v i).radius ((v i).count-1)).val +
      ((v j).radius ((v j).count-1)).val) < Critical.Interaction.radius (x i-x j)) :
    Nonempty (Joint ν (normalizedLaw Q) v
      (∫ ω, ∏ i, history (v i).test ((v i).count-1) (Annulus.move (x i) ω)
        ∂(normalizedLaw Q).toMeasure)) := by
  obtain ⟨a,z,ha,hl⟩ := (Plane.source s hν hS hp hQ).1
  exact Joint.realize_all hS ha s.normalized hl hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
