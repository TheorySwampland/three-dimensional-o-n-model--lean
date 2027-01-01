module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Actual

/-! Each basis vector may be realized on its own box. Enlarge
their normalized readings to a common box before taking any
linear combinations. This also works for a zero-dimensional sector. -/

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

open Stress.Multiple.Expansion (modes Mode Index)
open Selection.Letter.Packet.Field.Low (band)
variable [FiniteDimensional ℝ E] (hg : Reference.Generates G (normalizedLaw Q))
    (h : Sector E 3) (e : E ≃ₗ[ℝ] F)

theorem direction_mem {w : space Q Δ}
    (hw : Mode (magneticExtension (normalizedKernel Q)) Δ d w)
    {g : Word A n → ℝ} (hx : (v.cylinder g).read v.system - w ∈ (band Q Δ)ᗮ)
    (hn : n ≤ N) : e (E.orthogonalProjectionOnto w) ∈
      LinearMap.range (table (actual v) (physical v) hg h e N) := by
  have ht := table_enlarge (actual v) (physical v) hg h e hn g
  rw [table_apply,read_apply,actual_column,word_expand,h.direction (physical v) _ hw hx,map_smul] at ht
  have hy := Submodule.smul_mem _ ((ball n).val^d)⁻¹ ht
  rwa [inv_smul_smul₀ (Real.rpow_pos_of_pos (ball n).property d).ne'] at hy

theorem reach (hi : Selection.Letter.Packet.Field.Low.Inner v) :
    ∃ N, Function.Surjective (table (actual v) (physical v) hg h e N) := by
  let b := modes (physical v).conformal (physical v).bounded (v.system.finite 3)
  choose n g hg' using fun i => hi (b.basis i).val (b.basis i).property
  refine ⟨Finset.univ.sup n,LinearMap.range_eq_top.mp ?_⟩
  apply h.span (physical v) e (v.system.finite 3)
  intro i
  exact direction_mem hg h e (b.law i) (hg' i) (Finset.le_sup (f := n) (Finset.mem_univ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
