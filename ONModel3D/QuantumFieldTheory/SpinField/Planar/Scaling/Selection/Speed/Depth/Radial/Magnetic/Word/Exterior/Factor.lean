module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Patch

/-! Exponentiating either sign of the finite interaction
preserves its exact support and agrees rapidly with the original
factor in every moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)
variable {f g : ℕ → regular v.fixed}

open Reference.Action
open Reference.LocalTest renaming Density → Tilt
open Insertion (supported_boltzmann)
variable {r : ℕ} (s : Setup v r) (d : Fin r →₀ ℕ)

def field (D : ℕ) (d : Fin r →₀ ℕ) := patch v (term d s.dynamics.potential) D

theorem field_zero (D : ℕ) : field s D 0 = 0 := by rw [field,s.dynamics.initial,patch_zero]

def positive (D : ℕ) : Tilt (Fin r) v.estimates :=
  boltzmann v.estimates (field s D) (field_zero s D)

theorem negative_zero (D : ℕ) : (-field s D) 0 = 0 := by
  rw [Pi.neg_apply,field_zero,neg_zero]

def negative (D : ℕ) : Tilt (Fin r) v.estimates :=
  boltzmann v.estimates (-field s D) (negative_zero s D)

theorem positive_local (D : ℕ) : Supported (box (2*D)) ((positive s D).entry d) :=
  supported_boltzmann v.estimates (field_zero s D)
    (fun _ => patch_supported v _ D) d

theorem negative_local (D : ℕ) : Supported (box (2*D)) ((negative s D).entry d) := by
  refine supported_boltzmann v.estimates (negative_zero s D) (fun j => ?_) d
  rw [Pi.neg_apply,← neg_one_smul ℝ _]
  exact (patch_supported v _ D).smul _

theorem positive_size : Tame v (fun D => (positive s D).entry d) :=
  Tame.exponential (field_zero s) (fun _ => tame_patch v _) d

theorem negative_size : Tame v (fun D => (negative s D).entry d) :=
  Tame.exponential (h := fun D => -field s D) (negative_zero s)
    (fun j => (tame_patch v (term j s.dynamics.potential)).negative) d

theorem positive_close :
    Close (fun D => (factor s D).entry d) (fun D => (positive s D).entry d) :=
  Insertion.close_entry v.estimates
    (energy_zero v.homogeneous _ s.dynamics.initial) (field_zero s)
    (fun _ => Meet.Restart.Layer.adjusted_moderate v.fixed v.homogeneous _) (fun _ =>
      patch_close v _) d

theorem negative_close :
    Close (fun D => (reverseFactor s D).entry d) (fun D => (negative s D).entry d) := by
  refine Insertion.close_entry v.estimates (h := fun D => -energy v.homogeneous s.dynamics.potential D)
    (g := fun D => -field s D)
    (fun D => by rw [Pi.neg_apply,energy_zero v.homogeneous _ s.dynamics.initial,neg_zero])
    (negative_zero s) (fun j => (Meet.Restart.Layer.adjusted_moderate v.fixed v.homogeneous
      (term j s.dynamics.potential)).neg) (fun j => ?_) d
  let x := term j s.dynamics.potential
  change Close (-Meet.Restart.Layer.adjusted v.fixed v.homogeneous x) (-patch v x)
  rw [Close,neg_sub_neg]
  exact (patch_close v x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
