module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Region

/-! Single-colour windows avoiding the center span the full
magnetic interior under compact moment representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open Stress.Insertion.Radial (BoundedOrbit)
open Current.Lattice.Unique (regionSpace)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

/-- The conformal geometry for the actual magnetic probability.
No compactness of the radial operator at a nearby law is assumed. -/
structure Data (Q : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop where
  products : Collision.HasProducts Q
  moments : RepresentsCompactMoments Q K
  covariance : ConformalLaw Q Δ
  conformal : (magneticExtension K).IsConformal (fun _ => Δ)
  bounded : BoundedOrbit (magneticExtension K) Δ

abbrev Hall (K : Kernel 2) (Δ : ℝ) := Stress.Insertion.Radial.Space (magneticExtension K) Δ
abbrev Ambient (Q : FieldLaw 2) := Thermal.Bond.Magnetic Q
abbrev Inner (Q : FieldLaw 2) (x : Point 2) (r : Spacing) := localSpace Q x r.val
abbrev Outer (s : Data Q K Δ) (x : Point 2) (r : Spacing) :=
  Current.Lattice.Unique.outerSpace s.products Δ x r

open Stress.Shear.Net.Law (punctured_subset product product_ae product_component color_mem)

theorem placed_total (s : Data Q K Δ) (x : Point 2) (r : Spacing) :
    localSpace Q x r.val =
      (Submodule.span ℝ (Set.range (placed s.products Δ x r))).topologicalClosure := by
  rw [Window.placed_range]
  refine le_antisymm ?_ (Submodule.topologicalClosure_mono
    (Submodule.span_mono (punctured_subset x r.val Q)))
  unfold localSpace
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
  refine Submodule.span_le.mpr ?_
  rintro Y ⟨n,f,hs,he⟩
  have hy : Y = product s.products f := by
    apply Lp.ext
    filter_upwards [he, product_ae s.products f] with ω hω hv
    exact hω.trans hv.symm
  rw [hy, product_component]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  refine color_mem s.products s.moments l (fun i => projectTest (N := 2) (l i) (f i))
    (fun i => hasCompactSupport_projectTest (hs i).1 _) ?_
  exact fun i y hy => (hs i).2 y (tsupport_projectTest_subset (N := 2) (l i) _ hy)

theorem region_le (hm : Collision.HasProducts Q) {U : Set (Point 2)}
    (x : Point 2) (r : Spacing) (h : ∀ u ∈ U, Critical.Interaction.radius (u-x) < r.val) :
    regionSpace hm U ≤ Inner Q x r := by
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
  refine Submodule.span_le.mpr ?_
  rintro P ⟨a,ha,rfl⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a.n,a.tests,fun i => ?_,
    product_ae hm a.tests⟩)
  exact Law.inside_component (a.l i) (ha i).1 (fun u hu => h u ((ha i).2 hu))

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
