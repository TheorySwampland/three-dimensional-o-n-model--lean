module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Source
import Mathlib.Tactic.Ring

/-! The scalar neutral kernel with true magnetic units gives precisely the cubic observation of the embedded tangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud snap origin snap_origin region)
open Selection.Return.Local
open LocalTest (regular)
open Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Recovery.Letter
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)

local notation "b" => (width m:ℝ)
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

open Letter.Period.Magnetic.Short.Free (Fields)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Magnetic.Short.Spin (label)
open Smooth (kernel)
open Meet.Mixing (mean)

variable {α : ℝ} (W : Fields a α) (hW : W.seed = Seed.physical v h hp) (hα : Δ < α)

open Letter.Period (Neutral)
open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic

variable {he : Outer v} {z : Level s he 3} (π : Projection z) (w : Neutral s)
    (M : ℕ)

local notation "ρ" => residue a.drift M a.experiment.zero

open Network
open Letter.Period.Magnetic.Short (Cubic.row Cubic.embedding)
open scoped Matrix

variable {O : Flow.Family} (ho : Flow.Mark.Exterior O)

local notation "D" => stencil O
local notation "Y" => label W.spectrum W.seed ∘ Seed.Stencil.c (stencil O)

theorem factor (O : Flow.Family) :
    ρ (Short.Cubic.factor M W O) = ∏ i, ((stencil O).d i).val^Δ := by
  rw [Short.Cubic.factor,map_mul,map_pow,Fields.norm,Pair.residue_eval,Short.Power.inverseRoot_at _ W.one,
    one_pow,one_mul,Short.units,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [W.charge_at]
  change (O.2 i).first ^ Δ = (O.2 i).pin.2.1.val ^ Δ
  cases O.2 i <;> rfl

include ho

theorem row (y : Fin r → ℝ) :
    (∑ j, y j * ρ (kernel a M (Fin.cons (Smooth.neutral π w j) Y)
      (region (origin (D).x)))) * (∏ i, ((D).d i).val^Δ) =
    Short.Cubic.row M W ρ O ⬝ᵥ (Short.Cubic.embedding M W ρ w *ᵥ y) := by
  have he (j : Fin r) :
      ρ (kernel a M (Fin.cons (Smooth.neutral π w j) Y) (region (origin (D).x))) =
      ∑ i : Band.EnergyIndex v 3 3, ρ (W.spectrum.entry a M i (w.centered j)) *
        ρ (kernel a M (Short.outer W.spectrum Y 3 i) (region (origin (D).x))) := by
    rw [Short.head_change a M W.spectrum _ W.prepared.available (injective ho) _
      (show (3:ℝ) ≤ 3 from le_rfl),map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul]
    exact congrArg (fun x => ρ x * _)
      (Smooth.neutral_entry a M π w W.prepared.available W.spectrum i j)
  rw [← factor W M O,mul_comm]
  simp only [he,dotProduct,Short.Cubic.row,Short.Cubic.embedding,Matrix.mulVec,Matrix.of_apply,
    map_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show Y = Short.tags (label W.spectrum W.seed) O from rfl,
    show (D).x = Short.locations O from rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
