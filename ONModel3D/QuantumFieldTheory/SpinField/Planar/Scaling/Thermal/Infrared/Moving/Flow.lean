module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Projection

/-! A fixed physical dilation of a bounded row agrees with the radial
semigroup, as tested against separated smooth magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (ConformalLaw magneticExtension)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom Interior placed reflected radial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (BoundedOrbit flow)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Uniqueness.Rank.Radial.Wall (RealizesRow)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {X Y : Reading}

open Planar.Recovery.Layer.Match.Sphere.Row (pair pair_symm pair_move pair_invert invert_invert
  shrink_invert shrink_shrink shrink_unit pair_self)
namespace Chart
variable (h : Chart μ K Δ)

open Stress.Multiple.Expansion.Window (Word Table placed_window image_exact width)
open Net.Window (interior_of_valid radial_eq)
open Planar.Recovery.Layer.Match.Sphere (rev)
open Stress.Insertion.Radial (flow_symm)

theorem same {x y : Magnetic K Δ} (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (he : ∀ w : Word, ⟪x,radial K Δ w.block⟫_ℝ = ⟪y,radial K Δ w.block⟫_ℝ) :
    x = y := by
  let z := x-y
  obtain ⟨N,a,c,hr⟩ := image_exact hc (innerSL ℝ z) z
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  change ⟪z,z⟫_ℝ = 0
  change ⟪z,∑ i, c i • Word.vector (magneticExtension K) Δ (a i)⟫_ℝ = ⟪z,z⟫_ℝ at hr
  rw [← hr,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := he (a i)
  rw [radial_eq hc (show (a i).block.valid from (a i).valid)] at e
  rw [real_inner_smul_right,inner_sub_left]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr e)

include h in
theorem shrink_square (hx : X.inside) (hs : X.square μ) (r : Spacing) :
    (X.shrink Δ r).square μ :=
  hs.move h.covariance hx.good.compact r 0

/-- Shrinking an interior experiment applies the radial flow. -/
theorem project_flow (hx : X.inside) (hs : X.square μ) {r : Spacing} (hr : r.val ≤ 1) :
    h.project (hx.shrink Δ hr) (h.shrink_square hx hs r) =
      flow (magneticExtension K) Δ r.val (h.project hx hs) := by
  apply same h.conformal
  intro w
  have hw : w.block.valid := w.valid
  have hv : (w.block.place Δ r 0).valid :=
    Uniqueness.Rank.Radial.Wall.Read.scale_valid (Table.ofWords_valid
      (fun _ : Unit => w) (fun _ => 1)) Δ hr ()
  let a : Atom := ⟨_,interior_of_valid hw⟩
  let b : Atom := ⟨_,interior_of_valid hv⟩
  have hf : radial K Δ b.val = flow (magneticExtension K) Δ r.val (radial K Δ a.val) := by
    rw [radial_eq h.conformal hv,radial_eq h.conformal hw]
    exact placed_window h.conformal h.bounded hr w.l w.valid
  change ⟪_,radial K Δ a.val⟫_ℝ = ⟪_,radial K Δ a.val⟫_ℝ
  rw [h.project_word (hx.shrink Δ hr) (h.shrink_square hx hs r) a,flow_symm h.conformal h.bounded ⟨r.property,hr⟩,← hf,h.project_word _ _ b]
  change _ = Planar.Recovery.Layer.Match.Sphere.Row.pair μ X (((word a.val).shrink Δ r).invert Δ)
  have hg := (word_inside a.property).good
  rw [shrink_invert hg,pair_move h.covariance hx.good.compact
    (((hg.invert Δ).shrink Δ (rev r))).compact r 0]
  change _ = Planar.Recovery.Layer.Match.Sphere.Row.pair μ (X.shrink Δ r) ((((word a.val).invert Δ).shrink Δ (rev r)).shrink Δ r)
  have hu : width r (rev r) = unit := Subtype.ext (mul_inv_cancel₀ r.property.ne')
  rw [shrink_shrink,hu,shrink_unit]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
