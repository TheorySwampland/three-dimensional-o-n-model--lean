module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Support

/-! Transport the genuine finite cylinder to any similarity of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (affine preserving place inward_place)
open Letter.Packet.Field.Annulus (Local move move_zero)
open Recovery.Strong.Magnetic (record info info_le info_mono evaluate)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq)
open Thermal.Bond.Single (field reciprocalScale field_mul)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {X Y : Field 2 → ℝ} {U V : Set (Point 2)} {r : Spacing}
local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem cylinder_affine (Δ : ℝ) (x : Point 2) (r : Spacing)
    (hX : Cylinder U X) (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ y, r.val⁻¹ • (y-x) ∈ U → y ∈ V) :
    Cylinder V (X ∘ affine Δ x r) := by
  obtain ⟨S,P,rfl⟩ := hX
  let e := (Homeomorph.subRight x).trans (Dilation.space (reciprocalScale r)).toHomeomorph
  let f (i : ↥S) := SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (reciprocalScale r) i.val.val)
  have hc (i : ↥S) : HasCompactSupport ⇑(f i) := i.val.property.1.comp_homeomorph e
  have hv (i : ↥S) : tsupport ⇑(f i) ⊆ V :=
    fun y hy => h y (i.val.property.2 (tsupport_comp_subset_preimage ⇑i.val.val e.continuous hy))
  let g (u : ↥S → ℝ) := clip (P fun i => r.val ^ (Δ-3) * u i)
  have hg : Continuous g := continuous_const.max (continuous_const.min
    (P.continuous.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))))
  have he : ((fun ω => P (S.restrict (record U ω))) ∘ affine Δ x r) =
      (fun ω => g fun i => ω (f i)) := by
    funext ω
    exact (clip_eq (hx (affine Δ x r ω)).1 (hx (affine Δ x r ω)).2).symm
  rw [he]
  exact table_cylinder f hc hv g hg (fun _ => ⟨clip_nonneg _,clip_le_one _⟩)

theorem translate (x : Point 2) (hX : Cylinder U X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) (h : ∀ y ∈ U, y+x ∈ V) :
    Cylinder V (X ∘ Annulus.move x) := by
  have ha : affine 0 x unit = Annulus.move x := funext fun ω =>
    Depth.Radial.Magnetic.Word.Restore.SiteData.affine_unit 0 x ω
  rw [← ha]
  refine cylinder_affine _ _ _ hX hx ?_
  intro y hy
  change (1:ℝ)⁻¹ • (y-x) ∈ U at hy
  rw [inv_one,one_smul] at hy
  simpa only [sub_add_cancel] using h _ hy

theorem rescale (Δ : ℝ) (r : Spacing) (hX : Cylinder U X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) (h : ∀ y ∈ U, r.val⁻¹ • y ∈ V) :
    Cylinder V (X ∘ field Δ (reciprocalScale r)) := by
  have ha : affine Δ 0 (reciprocalScale r) = field Δ (reciprocalScale r) := by
    funext ω
    rw [affine,Function.comp_apply,move_zero]
  rw [← ha]
  refine cylinder_affine _ _ _ hX hx ?_
  intro y hy
  change (r.val⁻¹)⁻¹ • (y - 0) ∈ U at hy
  rw [inv_inv,sub_zero] at hy
  simpa only [inv_smul_smul₀ r.property.ne'] using h _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
