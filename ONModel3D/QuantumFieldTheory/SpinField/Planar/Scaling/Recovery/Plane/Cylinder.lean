module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides

/-! Magnetic cylinder predictions converge strongly on the original
coupling, with the plane fixed at time zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

open Critical Scaling Strong
open QFTInfra.Foundation (Point)
open Magnetic (info)
open Exterior (Cylinder)
open StatisticalMechanics
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane
open Separation.Boundary (Markov)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {U V : Set (Point 2)}
    {X Y : Field 2 → ℝ}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

theorem mirrored_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {b : Spacing} (hx : MemLp (X ∘ Mesh.field S z b) 2 ν.toMeasure) :
    ν.toMeasure[(X ∘ zeroMirror) ∘ Mesh.field S z b | face] =ᵐ[ν.toMeasure]
      ν.toMeasure[X ∘ Mesh.field S z b | face] := by
  have he : (X ∘ zeroMirror) ∘ Mesh.field S z b = (X ∘ Mesh.field S z b) ∘ Sample.turn := by
    funext σ
    simp only [Function.comp_apply,Sample.mirror hS]
  rw [he]
  exact Stiffness.Markov.given_mirror (i := 0) (c := 0)
    NonGaussian.Threshold.betaChi_pos (phase hν) (hx.integrable one_le_two)

/-- For one-sided magnetic cylinders the only continuum input is the
Markov property at zero. The order of the sides is arbitrary. -/
theorem Realization.cylinder
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Markov μ.toMeasure (info future) (info past) zeroRecord)
    (h : Sides U V) (hx : Cylinder U X) :
    Square ρ (fun n => ν.toMeasure[X ∘ Mesh.field S z (a n) | face] ∘ π n)
      (μ.toMeasure[X | zeroRecord] ∘ G) := by
  have hf (n) := hx.memLp_comp ν.toMeasure (r.measurable n)
  have hg (n) := hx.memLp_comp ν.toMeasure (Sample.measurable_mirror.comp (r.measurable n))
  have hy := h.mirror hx.measurable
  refine r.split ⟨zeroRecord,zeroRecord_le⟩ face_le (h.markov hj)
    (hx.memLp μ.toMeasure) (hx.memLp_comp μ.toMeasure Sample.measurable_mirror)
    hx.measurable hy hf hg (r.square hx) (Sample.reflected r hS hx) ?_ ?_ ?_ ?_
  · exact fun H hH n => h.factor hν hS hx.measurable hH.measurable
      (hf n) (hH.memLp_comp ν.toMeasure (r.measurable n))
  · exact fun H hH n => h.swap.factor hν hS hy hH.measurable
      (hg n) (hH.memLp_comp ν.toMeasure (r.measurable n))
  · exact fun n => h.factor hν hS hx.measurable hy (hf n) (hg n)
  · exact fun n => mirrored_prediction hν hS (hf n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
