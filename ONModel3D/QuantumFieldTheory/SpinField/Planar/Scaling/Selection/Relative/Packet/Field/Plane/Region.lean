module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Interior and exterior magnetic Hilbert spaces coincide with the
readings of the field in the corresponding open regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Critical.Interaction MeasureTheory Stress
open Filter
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Magnetic (info info_le evaluate)
open Current.Lattice.Unique (regionSpace regionSpace_ball regionSpace_le_outer)
open Stress.Multiple.Expansion.Window (Block placeTest_support placeTest_compact kelvin_acts)
open Shear.Net.Window (raw)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Geometry (interaction_radius radius_smul)

def chamber (x : Point 2) (r : Spacing) := {y | radius (y-x) < r.val}
def remote (x : Point 2) (r : Spacing) := {y | r.val < radius (y-x)}

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    (x : Point 2) (r : Spacing)

private theorem region_reads {U : Set (Point 2)} {F : Radial.Ambient Q}
    (h : F ∈ regionSpace s.regular.products U) :
    AEStronglyMeasurable[info U] F (normalizedLaw Q).toMeasure := by
  let L := lpMeas ℝ ℝ (info U) 2 (normalizedLaw Q).toMeasure
  have hc : IsClosed (L : Set (Radial.Ambient Q)) :=
    isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := (normalizedLaw Q).toMeasure) (info_le _)
  suffices regionSpace s.regular.products U ≤ L from
    mem_lpMeas_iff_aestronglyMeasurable.mp (this h)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨a,ha,rfl⟩
  have hp : Measurable[info U] (fun ω : Field 2 => ∏ i, ω (a.tests i)) := by
    let _ : MeasurableSpace (Field 2) := info U
    exact Finset.measurable_prod _ fun i _ =>
      evaluate (component_compact (a.l i) (ha i).1)
        ((component_support _ _).trans (ha i).2)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact hp.stronglyMeasurable.aestronglyMeasurable.congr
    (show ⇑(raw s.regular.products a) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => ∏ i, ω (a.tests i) from Shear.Net.Law.product_ae _ _).symm

include s in
theorem chamber_mem (F : Radial.Ambient Q) :
    F ∈ Radial.interior Q x r ↔
      AEStronglyMeasurable[info (chamber x r)] F (normalizedLaw Q).toMeasure := by
  refine ⟨fun hf => region_reads s ?_,Radial.support_ae s.regular (fun _ hy => hy)⟩
  unfold Radial.interior at hf
  rw [regionSpace_ball s.regular.products s.regular s.moments] at hf
  exact hf

private theorem exterior_le : Radial.exterior s x r ≤
    regionSpace s.regular.products (remote x r) := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) isClosed_closure
  rintro _ ⟨a,rfl⟩
  refine Current.Lattice.Unique.raw_mem _ ?_
  intro i
  refine ⟨placeTest_compact _ _ _ ((a.property.1.invert Δ).compact i),fun y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := placeTest_support Δ r x ((a.property.1.invert Δ).compact i) hy
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts Δ).support (a.property.1 i) hu
  change r.val < radius (r.val • inversion z + x - x)
  rw [add_sub_cancel_right,interaction_radius,radius_smul r.property.le,
    Insertion.Radial.inv_radius ((a.property.1 i).nonzero hz)]
  exact (lt_mul_iff_one_lt_right r.property).mpr
    (one_lt_inv₀ (Geometry.radius_pos ((a.property.1 i).nonzero hz)) |>.mpr
      (a.property.2 i z hz))

theorem remote_mem (F : Radial.Ambient Q) :
    F ∈ Radial.exterior s x r ↔
      AEStronglyMeasurable[info (remote x r)] F (normalizedLaw Q).toMeasure := by
  refine ⟨fun hf => region_reads s (exterior_le s x r hf),fun hf => ?_⟩
  exact regionSpace_le_outer _ Δ x r (U := remote x r) (fun _ hy => hy)
    (Annulus.region_ae s.regular hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
