module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Predict
import Mathlib.Tactic.Linarith

/-! The incoming norm of all child readings equals the square root of one joint reading on separated original and reflected supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical MeasureTheory Filter Finset
open Equator.Rigid (normalizedLaw)
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local region move)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Thermal.Bond.Single (field reciprocalScale)
open Inversion (Doubles)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {s : Radial.System Q Δ}
    {ι : Type} {a : ι → Ring} {S T : Finset ι} {t ε : ℝ} {i j : ι}
    {b : Ring} {f : Point 2 → Point 2} {k : Point 2 → ℝ}
    {X Y : ι → Field 2 → ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem Survey.measured_square (hx : Survey μ ε a S f X) (s : Radial.System Q Δ)
    (h : Tame b.pos b.size f k) (ht : 1 ≤ t) (hb : ∀ i ∈ S, (a i).Below t b)
    (hy : Survey μ ε a S h.reflected Y)
    (hd : ∀ i ∈ S, Doubles Δ (h.aim Δ (X i)) (Y i)) :
    ‖(hx.load h ht hb).read s‖^2 =
      ∫ ω, (∏ i ∈ S, h.aim Δ (X i)) ω * (∏ i ∈ S, Y i) ω ∂m₀ := by
  have hr := hx.normalize s h
  have hu : Local Recovery.Layer.Match.Sphere.unit (∏ i ∈ S, h.aim Δ (X i)) := by
    have hv : Cylinder (region Recovery.Layer.Match.Sphere.unit) (∏ i ∈ S, h.aim Δ (X i)) := by
      refine Cylinder.prod _ fun i hi => (hr.visible i hi).mono ?_
      rintro _ ⟨z,hz,rfl⟩
      exact lt_of_le_of_lt (h.child_view ht (hb i hi) ((a i).zone_subset hz)).2
        (by norm_num : (3:ℝ)/4 < 1)
    exact ⟨hv.measurable,1,fun ω => (abs_of_nonneg (hr.unit ω).1).trans_le (hr.unit ω).2⟩
  have hD := Doubles.product hd
  rw [← h.aim_prod] at hu hD ⊢
  exact Inversion.scale_square s (hx.load h ht hb) hu hD hy.unit

theorem Survey.instrument (hx : Survey μ ε a (insert j S) f X)
    (h : Tame (a j).pos (a j).size f k) :
    Local h.localRadius (X j ∘ Annulus.move (-(a j).pivot f k)) ∧
    Measurable[Recovery.Strong.Magnetic.info (Annulus.beyond 0 h.entry.val)]
      (X j ∘ Annulus.move (-(a j).pivot f k)) := by
  let U := {z | 2*h.sphere.val ≤ ρ z ∧ ρ z < 3*(a j).width k}
  have hj := mem_insert_self j S
  have hv : Cylinder U (X j ∘ Annulus.move (-(a j).pivot f k)) := by
    refine Inversion.translate _ (hx.visible _ hj) (hx.range _ hj) ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [← sub_eq_add_neg]
    exact h.parent_zone hz
  refine ⟨⟨(hv.mono (V := region h.localRadius) ?_).measurable,1,fun ω => ?_⟩,
    (hv.mono ?_).measurable⟩
  · intro z hz
    exact hz.2.trans h.support_lt
  · have hu := hx.range j hj (Annulus.move (-(a j).pivot f k) ω)
    exact (abs_of_nonneg hu.1).trans_le hu.2
  · intro z hz
    change _ ≤ Critical.Interaction.radius (z-0)
    rw [sub_zero]
    exact hz.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
