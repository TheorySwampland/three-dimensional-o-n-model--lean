module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Residual

/-! For a signed coefficient invariant under one-site resampling,
the squared resampling defect of its finite table is precisely an
error of testing the coefficient against a regularized cylinder. -/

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

variable (hL : L ∈ space v.fixed) (hC : Letter.Packet.Controlled L)
    (i : Site) (hi : ∀ x, L (eliminate v.estimates i x) = L x)

include hi in
theorem variance (n : ℕ) :
    ‖(V (box n)).val - condition v.q i (V (box n)).val‖^2 =
      deficit v L n (eliminate v.estimates i (V (box n))) := by
  let y := (V (box n)).val
  have hz : ⟪condition v.q i y,condition v.q i y⟫ = ⟪condition v.q i y,y⟫ := by
    rw [← show ⟪condition v.q i (condition v.q i y),y⟫ = ⟪condition v.q i y,condition v.q i y⟫
      from (Reference.LocalTest.residual v.q i)ᗮ.inner_starProjection_left_eq_right _ _,condition_twice]
  change ‖y - condition v.q i y‖^2 =
    L (eliminate v.estimates i (V (box n))) - ⟪condition v.q i y,y⟫
  rw [hi,← pairing v.estimates L _ _ (table_local ..),← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,hz,sub_self,sub_zero,
    real_inner_comm y (condition v.q i y)]

include hL hC hi in
theorem one_condition : Tendsto (fun n => ‖(V (box n)).val -
    condition v.q i (V (box n)).val‖) atTop (𝓝 0) := by
  have hm := moderate_table v.estimates hL
  have hx (z : ↥({i} : Finset Site) → A) :
      Tendsto (fun n => deficit v L n (times (conditional v.estimates i z)
        (atLetter v.estimates i z (V (box n))))) atTop (𝓝 0) :=
    residual_limit hL hC (frozen_moderate v.estimates i z hm)
      (fun n => frozen_support v.estimates i z (table_local ..)) _
  have hs : Tendsto (fun n => ‖(V (box n)).val -
      condition v.q i (V (box n)).val‖^2) atTop (𝓝 0) := by
    simp only [variance i hi,decompose,map_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun z _ => hx z)
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hs.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
