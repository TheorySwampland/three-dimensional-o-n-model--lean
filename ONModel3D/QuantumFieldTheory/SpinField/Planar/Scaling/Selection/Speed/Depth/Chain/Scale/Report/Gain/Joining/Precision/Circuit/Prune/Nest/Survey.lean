module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Contain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Cylinder
import Mathlib.Tactic.Linarith

/-! Each annular reading is a bounded magnetic cylinder in the current coordinates. Recenter first and then pass to the unit sphere. -/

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

structure Survey (P : FieldLaw 2) (ε : ℝ) (a : ι → Ring) (S : Finset ι)
    (f : Point 2 → Point 2) (X : ι → Field 2 → ℝ) : Prop where
  visible : ∀ i ∈ S, Cylinder (f '' (a i).zone) (X i)
  range : ∀ i ∈ S, ∀ ω, X i ω ∈ Set.Icc (0:ℝ) 1
  rare : ∀ i ∈ S, (∫ ω, X i ω ∂P.toMeasure) ≤ ε

variable {P : FieldLaw 2} (h : Tame b.pos b.size f k)

theorem Survey.mono (hx : Survey P ε a S f X) (h : T ⊆ S) : Survey P ε a T f X :=
  ⟨fun _ hi => hx.visible _ (h hi),fun _ hi => hx.range _ (h hi),fun _ hi => hx.rare _ (h hi)⟩

theorem product_value (S : Finset ι) (X : ι → Field 2 → ℝ) (ω : Field 2) :
    (∏ i ∈ S, X i) ω = ∏ i ∈ S, X i ω := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,Pi.mul_apply,ih]

theorem Survey.unit (hx : Survey P ε a S f X) (ω : Field 2) :
    (∏ i ∈ S, X i) ω ∈ Set.Icc (0:ℝ) 1 := by
  rw [product_value]
  exact ⟨prod_nonneg fun i hi => (hx.range i hi ω).1,
    prod_le_one₀ (fun i hi => (hx.range i hi ω).1) (fun i hi => (hx.range i hi ω).2)⟩

theorem Survey.aggregate (hx : Survey P ε a S f X) (ht : 1 ≤ t)
    (hb : ∀ i ∈ S, a i = b ∨ (a i).Below t b) (h : Tame b.pos b.size f k) :
    Cylinder {z | Critical.Interaction.radius (z-b.pivot f k) < h.support.val}
      (∏ i ∈ S, X i) :=
  Cylinder.prod _ fun i hi => (hx.visible i hi).mono (h.image_descendant ht (hb i hi))

def Tame.aim (h : Tame b.pos b.size f k) (Δ : ℝ) (Z : Field 2 → ℝ) :=
  (Z ∘ Annulus.move (-b.pivot f k)) ∘ field Δ (reciprocalScale h.sphere)

include h in
theorem aim_cylinder (Δ : ℝ) {Z : Field 2 → ℝ} (hx : Cylinder (f '' (a i).zone) Z)
    (hu : ∀ ω, Z ω ∈ Set.Icc (0:ℝ) 1) :
    Cylinder (h.view '' (a i).zone) (h.aim Δ Z) := by
  let U := (fun z => f z-b.pivot f k) '' (a i).zone
  have hh : Cylinder U (Z ∘ Annulus.move (-b.pivot f k)) := by
    refine Inversion.translate _ hx hu ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,sub_eq_add_neg ..⟩
  refine Inversion.rescale _ _ hh (fun ω => hu _) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,hz,rfl⟩

theorem Survey.normalize (hx : Survey μ ε a S f X) (s : Radial.System Q Δ)
    (h : Tame b.pos b.size f k) :
    Survey μ ε a S h.view (fun i => h.aim Δ (X i)) := by
  refine ⟨fun i hi => aim_cylinder h Δ (hx.visible i hi) (hx.range i hi),
    fun i hi _ => hx.range i hi _,?_⟩
  intro i hi
  have hp := Plane.Vertex.preserving s 0 (reciprocalScale h.sphere)
  have ht := (Annulus.move_preserving s.normalized (-b.pivot f k)).comp hp
  have hm := integral_map («μ» := m₀) ht.measurable.aemeasurable
    (hx.visible i hi).continuous.measurable.aestronglyMeasurable
  rw [ht.map_eq] at hm
  refine le_trans (le_of_eq ?_) (hx.rare i hi)
  refine Eq.trans (integral_congr_ae ?_) hm.symm
  exact .of_forall fun ω => by
    simp only [Tame.aim,Function.comp_apply,Plane.Vertex.affine,Annulus.move_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
