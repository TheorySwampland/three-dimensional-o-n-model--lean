module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling

/-! On every vanishing mesh with a nonzero magnetic limit the predictor
given all spins at time zero converges on the original coupling. The
lattice approximants need not be supported on a single side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Strong
open Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Separation.Transfer (Square)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem exists_realization (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ)) :
    ∃ ρ : Measure Block.Coupling.Space, IsProbabilityMeasure ρ ∧
      ∃ (π : ℕ → Block.Coupling.Space → Ω) (G : Block.Coupling.Space → Field 2),
        Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)) := by
  obtain ⟨ρ,hρ,π,G,hπ,hp,hG,hg,ht⟩ := Block.Coupling.exists_coupling hS hl
  exact ⟨ρ,hρ,π,G,fun n => ⟨hπ n,hp n⟩,⟨hG,hg⟩,fun n => (lattice_scaled hS z (a n)).1,ht⟩

theorem markov (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    Separation.Boundary.Markov μ.toMeasure (info future) (info past) zeroRecord :=
  Level.markov hν hS ha hl hn (stationary hν hS ha hl)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U V : Set (Point 2)}
    {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}

/-- The same realization works in both time orientations and for every
square-integrable one-sided observation of the limiting field. -/
theorem Realization.predict
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (h : Sides U V) (hm : AEStronglyMeasurable[info U] X μ.toMeasure)
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Square ρ (fun n => Z n ∘ π n) (X ∘ G)) :
    Square ρ (fun n => ν.toMeasure[Z n | face] ∘ π n) (μ.toMeasure[X | zeroRecord] ∘ G) :=
  r.extend (I := face) ⟨zeroRecord,zeroRecord_le⟩
    (fun _ hy => r.cylinder hν hS (markov hν hS ha hl hn) h hy) hm hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
