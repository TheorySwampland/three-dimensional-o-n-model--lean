module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates

/-! Constant low arrays form a finite-dimensional space. Its fixed part admits the same finite-dimensional argument even though the ambient lattice is infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Acceleration.Bundle (Sheet flat get)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed)
open Critical

variable (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]

def constants : Submodule ℝ (Sheet Site W) where
  carrier := flat Site W
  zero_mem' := (flat Site W).zero_mem
  add_mem' := (flat Site W).add_mem
  smul_mem' := by
    intro a x hx i j
    exact congrArg (a • ·) (hx i j)

theorem constants_finite [FiniteDimensional ℝ W] : FiniteDimensional ℝ (constants W) := by
  let L := (get (fun _ : Site => W) 0).toLinearMap.comp (constants W).subtype
  apply FiniteDimensional.of_injective L
  intro x y he
  change x.val 0 = y.val 0 at he
  refine Subtype.ext (lp.ext (funext fun i => ?_))
  exact (x.property i 0).trans (he.trans (y.property i 0).symm)

variable {Q : FieldLaw 2} {Δ : ℝ} (sp : Spectrum Q Δ) (p : ℝ)
local notation "U" => low Q Δ p
local notation "H" => Letter.Packet.Field.Annulus.Symmetry.fixed sp.system sp.orthogonal

def inputs : Submodule ℝ (Sheet Site U) where
  carrier := {x | x ∈ flat Site U ∧ ∀ i, (x i).val ∈ H}
  zero_mem' := ⟨(flat Site U).zero_mem,fun _ => (H).zero_mem⟩
  add_mem' := fun hx hy => ⟨(flat Site U).add_mem hx.1 hy.1,
    fun i => (H).add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro a x hx
    exact ⟨(constants U).smul_mem a hx.1,fun i => (H).smul_mem a (hx.2 i)⟩

theorem inputs_le : inputs sp p ≤ constants U := fun _ hx => hx.1

theorem inputs_finite [FiniteDimensional ℝ (low Q Δ p)] : FiniteDimensional ℝ (inputs sp p) := by
  let _ := constants_finite U
  exact FiniteDimensional.of_injective (Submodule.inclusion (inputs_le sp p))
    (Submodule.inclusion_injective _)

theorem inputs_closed [FiniteDimensional ℝ (low Q Δ p)] :
    IsClosed ((inputs sp p).toAddSubgroup : Set (Sheet Site U)) := by
  let _ := inputs_finite sp p
  exact (inputs sp p).isClosed_of_finiteDimensional

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
