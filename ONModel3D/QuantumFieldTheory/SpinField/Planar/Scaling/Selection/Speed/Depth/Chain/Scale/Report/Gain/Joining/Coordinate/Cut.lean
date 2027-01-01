module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Chart
import Mathlib.Tactic.Positivity

/-! A common spectral height and a common chart bound give a
polynomial local cost on all boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Letter.Packet.Field (Model mean mean_norm mean_refine)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus (Local)
open Spherical (Inner inward)
open Packet.Signed (Scene)
open Packet.Scene (word expand_word)
open Carrier.Balance (FixedOn)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (project)
open Critical.Cut (box_subset)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Reference.Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Spectrum.Base β L q} {κ : ℝ} {R : Spacing}
    {G : Reference.Source} {V : Hilbert q}
    (v : Scene x R κ) (s : Data v.μ K v.Δ) (hg : Reference.Generates G v.μ)

open Spherical.Permutation (sector)
open Stress.Shear.Positive (vacuum)
open Network.Flow.Cut (Combination)

variable {E : Submodule ℝ (Hall K v.Δ)} [FiniteDimensional ℝ E]
    {C : ℝ} {a j : ℕ} {f : Fin j → Combination}

theorem sector_valid (p : ℝ) : Sector (sector s v.signed p) p :=
  ⟨Spherical.Permutation.sector_low s v.signed p,
    Spherical.Permutation.stable s v.signed p⟩

theorem sector_vacuum (p : ℝ) : vacuum K v.Δ ∈ (sector s v.signed p)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw.2

theorem chart_bound (h : Sector E p) (u : Spherical.Rank.Chart E f C)
    (hC : 0 ≤ C) (hp : p ≤ a) :
    ReadBound x (Signed.read v s hg h u.coord) a (C*2^a) :=
  ⟨fun {_ _ _} hn hf => Signed.read_consistent v s hg h u.coord hn hf,
    fun _ _ hf => Signed.read_bound v s hg h u.coord hC u.forward hp hf⟩

variable [FiniteDimensional ℝ (Band (magneticExtension K) v.Δ p)]
    [FiniteDimensional ℝ (sector s v.signed p)]

theorem off_sector (hp : 0 ≤ p) (e : sector s v.signed p ≃ₗ[ℝ] F)
    (ha : Spectrum.Admitted x V) (hf : FixedOn x.strict n V)
    (hz : Signed.read v s hg (sector_valid v s p) e n V = 0) :
    Spherical.Heat.High s hg (v.cylinder (Packet.Scene.word x n V)) p :=
  Signed.read_high v s hg (sector_valid v s p) e (projected_sector v s hg hp ha hf) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
