module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Return
import Mathlib.Tactic.Linarith

/-! Apply Kelvin reflection simultaneously to all descendants, preserving their individual probability bounds. -/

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

theorem Survey.reflect (hx : Survey μ ε a S f X) (s : Radial.System Q Δ)
    (h : Tame b.pos b.size f k) (ht : 1 ≤ t) (hb : ∀ i ∈ S, (a i).Below t b) :
    ∃ Y : ι → Field 2 → ℝ, Survey μ ε a S h.reflected Y ∧
      ∀ i ∈ S, Doubles Δ (h.aim Δ (X i)) (Y i) := by
  have hn := hx.normalize s h
  have hp (i) (hi : i ∈ S) : h.view '' (a i).zone ⊆ Plane.Vertex.offPole := by
    rintro _ ⟨z,hz,rfl⟩ he
    have hv := (h.child_view ht (hb i hi) ((a i).zone_subset hz)).1
    change h.view z = 0 at he
    rw [he] at hv
    norm_num [QFTInfra.Foundation.radius] at hv
  have hall (i) : ∃ Z, i ∈ S → Doubles Δ (h.aim Δ (X i)) Z ∧
      Cylinder (h.reflected '' (a i).zone) Z ∧ ∀ ω, Z ω ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hi : i ∈ S
    · obtain ⟨Z,hZ⟩ := Inversion.cylinder_kelvin Δ (hn.visible i hi) (hn.range i hi)
        (hp i hi) (show inversion '' (h.view '' (a i).zone) ⊆ h.reflected '' (a i).zone by
          rw [Set.image_image]; exact Set.Subset.rfl)
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose Y hY using hall
  exact ⟨Y,⟨fun i hi => (hY i hi).2.1,fun i hi => (hY i hi).2.2,
    fun i hi => ((hY i hi).1.mean s).symm.trans_le (hn.rare i hi)⟩,
    fun i hi => (hY i hi).1⟩

variable (h : Tame b.pos b.size f k)

theorem Tame.aim_prod (h : Tame b.pos b.size f k) (Δ : ℝ) (S : Finset ι)
    (X : ι → Field 2 → ℝ) :
    h.aim Δ (∏ i ∈ S, X i) = ∏ i ∈ S, h.aim Δ (X i) := by
  funext ω
  simp only [Tame.aim,Function.comp_apply,product_value]

theorem Survey.load (hx : Survey μ ε a S f X) (h : Tame b.pos b.size f k)
    (ht : 1 ≤ t) (hb : ∀ i ∈ S, (a i).Below t b) :
    Local h.sphere ((∏ i ∈ S, X i) ∘ Annulus.move (-b.pivot f k)) := by
  have hz : Cylinder {z | ρ (z-b.pivot f k) < h.sphere.val} (∏ i ∈ S, X i) :=
    Cylinder.prod _ fun i hi => (hx.visible i hi).mono (h.image_child ht (hb i hi))
  have he : Cylinder (region h.sphere) ((∏ i ∈ S, X i) ∘ Annulus.move (-b.pivot f k)) := by
    refine Inversion.translate _ hz hx.unit ?_
    exact fun y hy => by rw [← sub_eq_add_neg]; exact hy
  refine ⟨he.measurable,1,fun ω => ?_⟩
  have hv := hx.unit (Annulus.move (-b.pivot f k) ω)
  exact (abs_of_nonneg hv.1).trans_le hv.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
