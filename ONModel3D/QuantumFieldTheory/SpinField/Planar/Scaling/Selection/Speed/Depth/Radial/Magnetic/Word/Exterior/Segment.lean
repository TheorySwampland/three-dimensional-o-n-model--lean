module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Origin

/-! A subcollection of interaction centers determines its own
finite exponential. Its entire support is contained in the union
of the translated square root patches. -/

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

def segment (D : ℕ) (U : Finset Site) (d : Fin r →₀ ℕ) :=
  ∑ i ∈ U, shiftMap v.fixed v.homogeneous i
    (crop v.fixed (Nat.sqrt D) (term d s.dynamics.potential))

theorem segment_zero (D : ℕ) (U : Finset Site) : segment s D U 0 = 0 := by
  have hz : crop v.fixed (Nat.sqrt D) 0 = 0 := Subtype.ext (map_zero _)
  simp [segment,s.dynamics.initial,hz]

def block (D : ℕ) (U : Finset Site) := boltzmann v.estimates (segment s D U) (segment_zero s D U)

def patches (D : ℕ) (U : Finset Site) := U.biUnion fun i => move i (box (Nat.sqrt D))

theorem stored (D : ℕ) (U : Finset Site) :
    Supported (patches D U) ((block s D U).entry d) := by
  refine supported_boltzmann v.estimates (segment_zero s D U) (fun e => ?_) d
  refine Supported.sum U _ fun i hi => ?_
  exact (moved_supported v.fixed v.homogeneous i (Nat.sqrt D) (term e s.dynamics.potential)).mono
    (subset_biUnion_of_mem (fun i => move i (box (Nat.sqrt D))) hi)

theorem covered (h : U ⊆ box D) : patches D U ⊆ box (2*D) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  rw [mem_box_norm]
  refine (norm_le_norm_sub_add x i).trans ((add_le_add ((mem_move_box ..).mp hx)
    (mem_box_norm.mp (h hi))).trans ?_)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by have := Nat.sqrt_le_self D; omega)

theorem block_local (h : U ⊆ box D) : Supported (box (4*D)) ((block s D U).entry d) :=
  (stored s d D U).mono ((covered h).trans (Cut.box_subset (by omega)))

theorem block_add (h : Disjoint U W) (D : ℕ) :
    (block s D (U ∪ W)).entry d =
      ∑ b ∈ HasAntidiagonal.antidiagonal d, times
        ((block s D U).entry b.1) ((block s D W).entry b.2) := by
  have he : segment s D (U ∪ W) = segment s D U + segment s D W := by
    funext e
    exact sum_union h
  unfold block
  simp only [he]
  exact entry_add v.estimates _ _ (segment_zero s D U) (segment_zero s D W) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
