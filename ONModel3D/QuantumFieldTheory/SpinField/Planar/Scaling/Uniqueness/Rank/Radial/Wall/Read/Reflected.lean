module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reflected.Action

/-! Shrinking a radial magnetic word dilates its reflected test in the
opposite direction. The fixed outer placement commutes with this second
dilation, before passage to random-variable classes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace
open Stress.Shear.Net.Window (Atom reflected)

variable {Q : FieldLaw 2} {Δ : ℝ}
open Stress.Shear.Net.Window (radial radial_eq interior_of_valid)
open Planar.Recovery.Layer.Match.Sphere (rev)
variable {s : Spacing}

private theorem reflect_place (Δ : ℝ) (s : Spacing) (a : Atom) :
    Dual.remote Δ (block Q (a.val.place Δ s 0)) =
      (Dual.remote Δ (block Q a.val)).shrink Δ (reciprocalScale s) := by
  change (((block Q a.val).shrink Δ s).invert Δ).shrink Δ quarter = _
  rw [Row.shrink_invert (block_inside Q a).good,Row.shrink_shrink,Dual.remote,Row.shrink_shrink]
  have he : width quarter (rev s) = width (reciprocalScale s) quarter :=
    Subtype.ext (mul_comm _ _)
  rw [he]

theorem reflected_flow (hs : Scales Q Δ) (hm : Collision.HasProducts (normalizedLaw Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ) (ht : s.val ≤ 1) (w : Word) :
    ∃ b : Atom, radial (normalizedKernel Q) Δ b.val =
      flow (magneticExtension (normalizedKernel Q)) Δ s.val
        (radial (normalizedKernel Q) Δ (atom w).val) ∧
      pull Q (reflected hm Δ 0 quarter b) =
        action hs (reciprocalScale s) (pull Q (reflected hm Δ 0 quarter (atom w))) := by
  have hv : (w.block.place Δ s 0).valid :=
    scale_valid (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ ht ()
  let b : Atom := ⟨_,interior_of_valid hv⟩
  refine ⟨b,?_,?_⟩
  · rw [radial_eq hg.conformal hv,radial_eq hg.conformal
      (show (atom w).val.valid from w.valid)]
    exact placed_window hg.conformal hg.bounded ht w.l w.valid
  apply Lp.ext
  refine (reflected_value hm b Δ).trans ?_
  change (Dual.remote Δ (block Q ((atom w).val.place Δ s 0))).apply =ᵐ[Q.toMeasure] _
  rw [reflect_place]
  exact (action_row hs (reciprocalScale s) (reflected_value hm (atom w) Δ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
