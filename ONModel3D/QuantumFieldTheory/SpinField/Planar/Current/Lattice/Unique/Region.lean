module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Exterior

/-!
# Square-integrable functions of the field in an open region

These are the limits in square mean of magnetic products whose windows are
compactly supported in the region. Several windows may overlap. If the
region stays away from a closed ball, every such function is seen outside
that ball.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Window (unitTest unit_apply unit_compact unit_support unplace)
open Stress.Multiple.Expansion.Window (kelvin_acts)

variable {μ : FieldLaw 2} {Δ : ℝ} {U V : Set (Point 2)}


/-- All windows of a product are compactly supported in the region. -/
@[expose] def Within (U : Set (Point 2)) (a : Block) : Prop :=
  ∀ i, HasCompactSupport ⇑(a.f i) ∧ tsupport ⇑(a.f i) ⊆ U

/-- The closed span of the magnetic products of the region. -/
@[expose] def regionSpace (hm : HasProducts μ) (U : Set (Point 2)) : Submodule ℝ (Space μ) :=
  (Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ P = raw hm a}).topologicalClosure

theorem Within.mono {a : Block} (h : Within U a) (hUV : U ⊆ V) : Within V a :=
  fun i => ⟨(h i).1, (h i).2.trans hUV⟩

theorem raw_mem (hm : HasProducts μ) {a : Block} (h : Within U a) : raw hm a ∈ regionSpace hm U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, h, rfl⟩)

theorem regionSpace_mono (hm : HasProducts μ) (hUV : U ⊆ V) : regionSpace hm U ≤ regionSpace hm V :=
  Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨a, ha, he⟩ => ⟨a, ha.mono hUV, he⟩)

/-- A product outside a closed ball is the inversion of one inside it. -/
theorem exists_reflected (hm : HasProducts μ) (Δ : ℝ) {x : Point 2} {r : Spacing} {a : Block}
    (ha : Within {y | r.val < Critical.Interaction.radius (y - x)} a) :
    ∃ b : Atom, raw hm a = reflected hm Δ x r b := by
  let c := a.map (unitTest Δ r x)
  have hs (i) (u : Point 2) (hu : u ∈ tsupport ⇑(c.f i)) : 1 < radius u := by
    have he := (ha i).2 (unit_support Δ r x (a.f i) hu)
    change r.val < Critical.Interaction.radius (r.val • u + x - x) at he
    rw [add_sub_cancel_right, Stress.Geometry.interaction_radius, Stress.Geometry.radius_smul r.property.le] at he
    exact (lt_mul_iff_one_lt_right r.property).mp he
  have hg : c.good := by
    intro i
    refine ⟨unit_compact Δ r x (ha i).1, fun h0 => ?_⟩
    have := hs i 0 h0
    norm_num [radius] at this
  have hb : Interior (c.invert Δ) := by
    refine ⟨hg.invert Δ, fun i y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (kelvin_acts Δ).support (hg i) hy
    change radius (inversion u) < 1
    rw [Stress.Insertion.Radial.inv_radius ((hg i).nonzero hu)]
    exact inv_lt_one_of_one_lt₀ (hs i u hu)
  refine ⟨⟨c.invert Δ, hb⟩, ?_⟩
  rw [reflected, Block.invert_twice hg Δ, unplace]

theorem regionSpace_le_outer (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing)
    (hU : ∀ y ∈ U, r.val < Critical.Interaction.radius (y - x)) :
    regionSpace hm U ≤ outerSpace hm Δ x r := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro P ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := exists_reflected hm Δ (ha.mono fun y hy => hU y hy)
  exact ⟨b, hb.symm⟩

theorem regionSpace_ball (hm : HasProducts μ) (hr : Scaling.FirstZero.RegularLaw μ)
    {K : Kernel 2} (h : RepresentsCompactMoments μ K) (x : Point 2) (r : ℝ) :
    localSpace μ x r = regionSpace hm {y | Critical.Interaction.radius (y - x) < r} := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_ isClosed_closure)
  · rw [Law.localSpace_eq_punctured hr h]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro P ⟨n, l, f, hf, hP⟩
    refine ⟨⟨n, l, f⟩, fun i => ⟨(hf i).1, (hf i).2.2⟩, Lp.ext ?_⟩
    filter_upwards [hP, Law.product_ae hm (⟨n, l, f⟩ : Block).tests] with ω h₁ h₂
    exact h₁.trans h₂.symm
  · refine Submodule.span_le.mpr ?_
    rintro P ⟨a, ha, rfl⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a.n, a.tests, fun i => ?_,
      Law.product_ae hm a.tests⟩)
    exact Law.inside_component (a.l i) (ha i).1 (ha i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
