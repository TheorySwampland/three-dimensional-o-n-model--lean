module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Match

/-! At the center the spherical reading is the local vector of
the given normalized physical model, with the same letter kernel. -/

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

theorem physical (v : Model Q Δ m A) : Data (normalizedLaw Q) (normalizedKernel Q) Δ where
  products := v.system.regular.products
  moments := v.system.moments
  covariance := v.system.normalized
  conformal := v.system.geometry.conformal
  bounded := v.system.geometry.bounded

abbrev actual (v : Model Q Δ m A) :
    Packet.Scene (base v) v.radius (Classical.choose v.actual.positive) where
  μ := normalizedLaw Q
  Δ := Δ
  W := v.W
  a := v.a
  u := v.u
  wide := v.wide
  actual := v.actual
  margin := v.margin
  narrow := v.narrow
  floor := (Classical.choose_spec v.actual.positive).2
  conformal := v.system.normalized
  orthogonal := v.orthogonal
  separated := v.separated _
  equivariant := v.equivariant
  contract := v.contract v.u v.room.le v.narrow

variable (hg : Reference.Generates G (normalizedLaw Q))

theorem actual_column (n : ℕ) (V : Hilbert v.q) :
    column (actual v) (physical v) hg n V =
      (v.cylinder (word (base v) n V)).read v.system := rfl

theorem actual_observes {w : space Q Δ} (o : Selection.Letter.Packet.Field.Low.Observation v d w)
    (hr : FixedOn (base v).strict n V) :
    Observes o V ((ball n).val^d * ⟪column (actual v) (physical v) hg n V,w⟫) := by
  rw [actual_column]
  exact ⟨⟨V,Joining.Lifting.Lattice.regular_of_fixed hr⟩,rfl,o.local_read (expand_word hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
