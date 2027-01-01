module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Detection

/-! Use the same model for the scalar readings, the radial action,
and the detection of the lifted coordinate at the root. -/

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

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen mem_eigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting (Frame)
open Joining.Lifting.Lattice (base)
open Carrier.Balance (FixedOn)
open Carrier.Spin.Signal (Observes)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n N a : ℕ} {v : Model Q Δ m A} {d C : ℝ} {G : Reference.Source}
    {E : Submodule ℝ (space Q Δ)} {V : Hilbert v.q}

open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Joining.Lifting.Change (Chart Rate)
open Selection.Letter.Packet.Field.Low (band Outer)
open Joining.Lifting.Lattice (Match Intertwines)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : Frame (base v) F} {u : f.Coordinates a N C}
    (he : Outer v) (h : Sector E 3) (hf : E ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal)
    (e : E ≃ₗ[ℝ] F) (hg : Reference.Generates G (normalizedLaw Q))
    (hr : ∀ n, u.read n = read (actual v) (physical v) hg h e n)
    (hi : ∀ n V, Spectrum.Admitted (base v) V → FixedOn (base v).strict n V →
      let := v.system.finite 3
      (band Q Δ).starProjection (column (actual v) (physical v) hg n V) ∈ E)
    (hd : f.shift = (h.action (physical v) (one_lt_two.trans v.wide)).shift e)

include hd in
theorem intertwines : Intertwines (agreement he h hf e hg u hr hi) := by
  intro d _ w hw _ z
  change test e w (f.shift z) = _ * test e w z
  rw [hd]
  exact shift_eigen h (physical v) e _ (mem_eigen.mp hw.1) z

include he hf hr hi hd in
theorem detected (hC : 0 ≤ C) (hL : Chart e.symm B)
    (hG : ∀ k ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ P > (0:ℝ), ∃ b ≥ (0:ℝ), f.Crude (4*k) c P b)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : u.Updates ∧ f.Detected ∧ Rate e.symm f.shift 0 := by
  have ht : Rate e.symm f.shift 0 := by rw [hd]; exact shift_rate h (physical v) e _
  have hx := (agreement he h hf e hg u hr hi).center he
    (intertwines he h hf e hg hr hi hd) hC hL ht hG hν hS hp hQ
  exact ⟨hx.1,hx.2,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
