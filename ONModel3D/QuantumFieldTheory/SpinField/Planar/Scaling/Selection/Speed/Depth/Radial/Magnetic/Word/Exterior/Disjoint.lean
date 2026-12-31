module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Segment

/-! Disjoint sets of centers multiply exactly, even if their
physical supports overlap. This factorization holds before passing
to the arc. -/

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

open Module MvPowerSeries
open StatisticalMechanics
open Meet.Restart.Layer (shiftMap)
open Insertion.Variation (moved_supported)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {D : ℕ} {U W : Finset Site}
local notation "J" => Fin r →₀ ℕ

def piece (D : ℕ) (U : Finset Site) := visible v (box (4*D)) (block s D U).entry

theorem piece_zero (D : ℕ) (U : Finset Site) (y : ↥(box (4*D)) → A) :
    constantCoeff (piece s D U y) = 1 :=
  visible_one (v := v) _ (block s D U).initial _

theorem piece_full (D : ℕ) : piece s D (box D) = inside s D := rfl

theorem piece_mul (hU : U ⊆ box D) (hW : W ⊆ box D) (h : Disjoint U W)
    (y : ↥(box (4*D)) → A) :
    piece s D (U ∪ W) y = piece s D U y * piece s D W y := by
  ext k
  unfold piece
  rw [visible_coeff,block_add s k h,coeff_mul,Exterior.value,Submodule.coe_sum,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [visible_coeff,visible_coeff]
  exact value_product (v := v) (block_local s _ hU) (block_local s _ hW) y

theorem piece_empty (D : ℕ) (y : ↥(box (4*D)) → A) : piece s D ∅ y = 1 := by
  have h : piece s D ∅ y ≠ 0 := fun hz =>
    one_ne_zero ((piece_zero s D ∅ y).symm.trans ((congrArg constantCoeff hz).trans (map_zero _)))
  apply mul_left_cancel₀ h
  rw [← piece_mul s (empty_subset _) (empty_subset _) (disjoint_empty_left _),empty_union,mul_one]

theorem piece_equal (hU : U ⊆ box D) {x y : ↥(box (4*D)) → A}
    (h : ∀ i, i.val ∈ patches D U → x i = y i) : piece s D U x = piece s D U y := by
  have hs := (covered hU).trans (Cut.box_subset (show 2*D ≤ 4*D by omega))
  have he : project hs x = project hs y := funext fun i => h _ i.property
  ext k
  unfold piece
  rw [visible_coeff,visible_coeff,value_restrict (v := v) hs (stored s k D U) x,
    value_restrict (v := v) hs (stored s k D U) y,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
