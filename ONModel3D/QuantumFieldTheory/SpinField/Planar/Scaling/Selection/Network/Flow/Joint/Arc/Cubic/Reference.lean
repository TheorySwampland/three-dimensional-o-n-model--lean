module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Series

/-! Each cubic row on an actual outer word has the same real
reduction at every stationary cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic

open Letter.Period.Magnetic.Short
open Letter.Period.Magnetic.Short.Cubic (row bank embedding factor)
open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)


variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)


open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Letter.Period.Magnetic.Short.Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)

local notation "W" => Letter.Period.Magnetic.Short.Spin.label u.spectrum u.seed

open Letter.Period (Neutral)
open scoped RealInnerProductSpace
variable (w : Neutral s)


local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "σ₀" => Letter.Period.Separated.residue (M := M) a.experiment.zero
variable (N : ℕ)

theorem row_base {O : Family} (ho : Exterior O) (i : I₃) :
    σ₀ (row (J := Q₀) M u π₀ O i) =
      Letter.Period.Separated.residue (M := N) a.experiment.zero
        (row (J := Letter.Period.Separated.Quotient a.drift N) N u
          (Letter.Period.Separated.project a.drift N) O i) := by
  have hy : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  obtain ⟨z,hz⟩ := kernel_series a u.prepared.available (outer u.spectrum (tags W O) 3 i) hy
  rw [row,row,Letter.Period.Separated.residue_project,Letter.Period.Separated.residue_project,
    ← hz M,← hz N]
  simp only [Letter.Period.Magnetic.Short.Cubic.factor,Letter.Period.Magnetic.Short.units,Fields.norm,Fields.charge,map_mul,map_pow,map_prod,Pair.residue_eval]

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ}

omit [Fintype κ] in
theorem bank_base (hf : Network.Flow.Fit F) :
    (bank (J := Q₀) M u π₀ F).map σ₀ =
      (bank (J := Letter.Period.Separated.Quotient a.drift N) N u
        (Letter.Period.Separated.project a.drift N) F).map
        (Letter.Period.Separated.residue (M := N) a.experiment.zero) := by
  ext i j
  simp only [Matrix.map_apply,bank,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul,AlgHom.commutes]
  refine Finset.sum_congr rfl fun k _ => congrArg (fun x : ℝ => algebraMap ℝ ℝ (F.ends.left i k) * x) ?_
  exact row_base M u N (Network.Flow.Mark.exterior_top hf k) j

theorem embedding_same :
    (embedding (J := Q₀) M u π₀ w).map σ₀ =
      (embedding (J := Letter.Period.Separated.Quotient a.drift N) N u
        (Letter.Period.Separated.project a.drift N) w).map
        (Letter.Period.Separated.residue (M := N) a.experiment.zero) := by
  ext i j
  exact (Letter.Period.Magnetic.Short.Cubic.embedding_base (J := Q₀) M u π₀ w σ₀
    (fun y => Letter.Period.Separated.residue_project a.experiment.zero y) i j).trans
    (Letter.Period.Magnetic.Short.Cubic.embedding_base
      (J := Letter.Period.Separated.Quotient a.drift N) N u
      (Letter.Period.Separated.project a.drift N) w
      (Letter.Period.Separated.residue a.experiment.zero)
      (fun y => Letter.Period.Separated.residue_project a.experiment.zero y) i j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic
