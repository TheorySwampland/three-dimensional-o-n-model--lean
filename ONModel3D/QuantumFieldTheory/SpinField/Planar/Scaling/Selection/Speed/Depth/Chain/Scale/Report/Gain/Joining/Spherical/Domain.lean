module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Region

/-! An observable of one entire finite table lies in the appropriate physical space after either placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress.Geometry
open Insertion.Radial (inv_radius)

variable {ι : Type} [Fintype ι] {A : Table ι} {g : ℝ → ℝ} {G : Reference.Source}

theorem local_value {U : Set (Point 2)} (ha : A.InRegion U) :
    Measurable[info U] A.value := by
  let _ : MeasurableSpace (Field 2) := info U
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  refine Finset.measurable_prod _ fun j _ => evaluate
    (Block.tests_compact (ha i).compact j) ?_
  exact Set.Subset.trans (tsupport_comp_subset
    (g := fun x : ℝ => x • EuclideanSpace.single ((A.term i).l j) (1:ℝ))
      (zero_smul _ _) ((A.term i).f j)) ((ha i).subset j)

variable (s : Data Q K Δ) (hreg : Reference.Generates G Q)

include hreg

theorem placed_inside (ha : A.valid) (r : Spacing) (hg : Measurable g)
    (hx : MemLp (fun ω => g ((A.place Δ r 0).value ω)) 2 Q.toMeasure) :
    hx.toLp _ ∈ Inner Q 0 r := by
  have hh := ha.region.place Δ r 0
  refine region_le (products hreg) 0 r ?_ (support_lp hreg hx (hg.comp (local_value hh)))
  rintro _ ⟨y,hy,rfl⟩
  rw [add_sub_cancel_right,interaction_radius,radius_smul r.property.le]
  exact (mul_lt_iff_lt_one_right r.property).mpr hy.2

theorem placed_outside (ha : A.valid) (r : Spacing) (hg : Measurable g)
    (hx : MemLp (fun ω => g (((A.invert Δ).place Δ r 0).value ω)) 2 Q.toMeasure) :
    hx.toLp _ ∈ Outer s 0 r := by
  have hh := (ha.region.invert (fun h => h.1 rfl) Δ).place Δ r 0
  refine Current.Lattice.Unique.regionSpace_le_outer s.products Δ 0 r ?_
    (support_lp hreg hx (hg.comp (local_value hh)))
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  rw [add_sub_cancel_right,interaction_radius,radius_smul r.property.le,inv_radius hy.1]
  exact (lt_mul_iff_one_lt_right r.property).mpr ((one_lt_inv₀ (radius_pos hy.1)).mpr hy.2)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
