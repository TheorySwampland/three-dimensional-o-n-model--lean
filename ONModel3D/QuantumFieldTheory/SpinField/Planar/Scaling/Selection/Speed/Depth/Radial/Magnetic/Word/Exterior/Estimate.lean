module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Replace

/-! The exterior table is an ordinary projection of the product
of the inverse tilt with the original signed table. This yields
polynomial bounds on all its moments uniformly in the window. -/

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
open Letter.Center (reading)
local notation "J" => Fin r →₀ ℕ

def outer (D : ℕ) := table v.estimates (term d (shell s D)) (curtain D D)

theorem outer_local (D : ℕ) : Supported (curtain D D) (outer s d D) := table_local ..

theorem outer_eq (D : ℕ) :
    outer s d D = Exterior.projection v D D
      (∑ b ∈ HasAntidiagonal.antidiagonal d, times ((negative s D).entry b.1)
        (table v.estimates (term b.2 s.dynamics.Q) (box (4*D)))) := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro x
  rw [outer,full,Exterior.projection,restrict_eq,← localize_inner v.fixed,← restrict_eq,
    Submodule.coe_sum,inner_sum,shell,lift_term,LinearMap.sum_apply]
  let u := restrictTo v.fixed (curtain D D) x
  have hu : Supported (box (4*D)) u := (project_local _ _).mono sdiff_subset
  refine sum_congr rfl fun b _ => ?_
  rw [times_inner]
  have ht := (negative_local s b.1 D).mono (Cut.box_subset (show 2*D ≤ 4*D by omega))
  exact (pairing v.estimates (term b.2 s.dynamics.Q) (box (4*D)) _ (ht.times hu)).symm

theorem polynomial_table : Moderate
    (fun D => table v.estimates (term d s.dynamics.Q) (box (4*D))) := by
  intro p hp
  obtain ⟨E,hE,b,h⟩ := growth v.estimates (Density.coefficient s d) p hp
  refine ⟨b,E*4^b,by positivity,.of_forall fun D => ?_⟩
  refine (h (4*D) _ le_rfl).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hE
  unfold stageWeight
  rw [← mul_pow,Nat.cast_mul]
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _

theorem outer_moderate : Moderate (outer s d) := by
  have hm := Insertion.Moderate.sum (HasAntidiagonal.antidiagonal d)
    (fun b D => times ((negative s D).entry b.1)
      (table v.estimates (term b.2 s.dynamics.Q) (box (4*D))))
    (fun b _ => (negative_size s b.1).moderate.product (polynomial_table s b.2))
  intro p hp
  obtain ⟨k,C,hC,h⟩ := hm p hp
  refine ⟨k,C,hC,?_⟩
  filter_upwards [h] with D hD
  rw [outer_eq]
  exact (project_moment v (by omega : 1 ≤ p) D D _).trans hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
