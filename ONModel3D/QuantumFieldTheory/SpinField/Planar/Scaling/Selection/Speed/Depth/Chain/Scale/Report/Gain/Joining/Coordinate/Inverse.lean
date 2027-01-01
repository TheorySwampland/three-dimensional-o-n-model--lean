module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Regular

/-! Invert the finite reading of the chosen table family. There
is no inverse to be taken in the space of all letter potentials. -/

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

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (FixedOn fixed_expand)
open Carrier.Spin (carryWord)
open Spectrum (Base Admitted)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q} {V : Hilbert q}

open scoped Ring
open Carrier.Contact (Words Follows)
open Joining.Lifting (Frame)
open Speed.Depth.Radial.Magnetic.Actual.Pin (regular)

namespace Panel

variable [FiniteDimensional ℝ F] (w : Panel β F N) (x : Base β L q)
    (M : Hilbert q →ₗ[ℝ] F) {H : ℝ} (D : F ≃ₗ[ℝ] F)

def response : F →L[ℝ] F :=
  (M.comp (w.seed x)).toContinuousLinearMap

def back : F →L[ℝ] F := (w.response x M)⁻¹ʳ

def frame : Frame x F where
  seed := (w.seed x).comp (w.back x M).toLinearMap
  shift := D

theorem frame_apply (z : F) : (w.frame x M D).seed z = w.seed x (w.back x M z) := rfl

structure Right (w : Panel β F N) (x : Base β L q) (M : Hilbert q →ₗ[ℝ] F) (H : ℝ) : Prop where
  exact_read : ∀ z, M (w.seed x (w.back x M z)) = z
  bound : ‖w.back x M‖ ≤ H

theorem back_center (he : ∀ z, M (w.seed x z) = z) : w.back x M = 1 := by
  have hm : w.response x M = 1 := ContinuousLinearMap.ext he
  rw [back,hm,Ring.inverse_one]

theorem frame_center (he : ∀ z, M (w.seed x z) = z) (z : F) :
    (w.frame x M D).seed z = w.seed x z := by
  rw [frame_apply,w.back_center x M he]
  rfl

theorem right_center (he : ∀ z, M (w.seed x z) = z) (hH : ‖(1 : F →L[ℝ] F)‖ ≤ H) :
    w.Right x M H := by
  constructor
  · intro z
    rw [w.back_center x M he]
    exact he z
  rwa [w.back_center x M he]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
