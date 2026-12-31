module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Cost

/-! Deleting arbitrary interaction centers leaves a polynomial
bound on the arc density independent of which centers were
deleted. No exponential in the number of retained terms enters
the estimate. -/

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

open Meet.Restart.Layer (finite_lp shiftMap_apply translate_norm card_bound)

variable {U₀ : ℕ → Finset Site} (hU : ∀ D, U₀ D ⊆ box D)

include hU

theorem segment_moderate : Moderate (fun D => segment s D (U₀ D) d) := by
  let x := term d s.dynamics.potential
  intro p hp
  refine ⟨3,8*moment p x,mul_nonneg (by norm_num) (moment_nonneg ..),.of_forall fun D => ?_⟩
  let z := crop v.fixed (Nat.sqrt D) x
  have hc : ((U₀ D).card:ℝ) ≤ 8 * stageWeight 3 D := by
    refine card_bound 0 D ?_
    intro i hi
    simpa only [zero_add] using (mem_move (Λ := box D) 0 i).mpr (hU D hi)
  change lpNorm (∑ i ∈ U₀ D, shiftMap v.fixed v.homogeneous i z : regular v.fixed).val
    p v.q.toMeasure ≤ _
  rw [Submodule.coe_sum]
  refine (finite_lp (U₀ D) (fun i => (shiftMap v.fixed v.homogeneous i z).val)
      (by omega : 1 ≤ p) (fun _ _ => regular_moment _ p)).trans ?_
  simp only [shiftMap_apply,translate_norm,sum_const,nsmul_eq_mul]
  conv_rhs => rw [mul_right_comm (8:ℝ)]
  exact mul_le_mul hc (crop_moment (v := v) x _ hp) (moment_nonneg ..)
    (mul_nonneg (by positivity) (weight_nonneg ..))

theorem pieces_moderate : Moderate (fun D => (block s D (U₀ D)).entry d) :=
  Insertion.moderate_entry v.estimates (h := fun D => segment s D (U₀ D))
    (fun D => segment_zero s D _) (fun j => segment_moderate s j hU) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
