module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Chart

/-! An interior row gives a radial vector of no larger norm. Smooth
magnetic products have their usual integrated radial vectors. -/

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

def localRow (hx : X.inside) (hs : X.square μ) : localSpace μ 0 unit.val :=
  Classical.choose (local_mem h.regular hx hs)

theorem local_value (hx : X.inside) (hs : X.square μ) :
    RealizesRow X (h.localRow hx hs : Net.Space μ) :=
  Classical.choose_spec (local_mem h.regular hx hs)

def project (hx : X.inside) (hs : X.square μ) : Magnetic K Δ :=
  h.contract (h.localRow hx hs)

theorem project_pair (hx : X.inside) (hs : X.square μ) (hy : Y.inside) (ht : Y.square μ) :
    ⟪h.project hx hs,h.project hy ht⟫_ℝ = pair μ X (Y.invert Δ) :=
  h.reflected_inner (h.local_value hx hs) (h.local_value hy ht) hy.good

theorem project_word (hx : X.inside) (hs : X.square μ) (a : Atom) :
    ⟪h.project hx hs,radial K Δ a.val⟫_ℝ = pair μ X ((word a.val).invert Δ) := by
  rw [project,← h.cross]
  exact (h.local_value hx hs).inner (reflected_word h.regular.products _ a)

theorem word_project (a : Atom) (hs : (word a.val).square μ) :
    h.project (word_inside a.property) hs = radial K Δ a.val := by
  refine Net.Packet.single (V := fun a : Atom => radial K Δ a.val)
    (Net.Window.placed_total h.regular h.moments Δ 0 unit)
    (Net.Window.reflected_isometry h.regular.products h.covariance 0 unit)
    (Net.Window.cross h.regular.products h.moments h.covariance h.conformal 0 unit) _ a ?_
  apply Lp.ext
  exact (show ⇑(h.localRow (word_inside a.property) hs : Net.Space μ) =ᵐ[μ.toMeasure] _ from
    h.local_value _ _).trans (show _ =ᵐ[μ.toMeasure] _ from placed_word h.regular.products Δ a).symm

theorem norm_project (hx : X.inside) (hs : X.square μ) (hb : ∀ ω, |X.apply ω| ≤ 1) :
    ‖h.project hx hs‖ ≤ 1 := by
  refine (h.norm_contract _).trans ?_
  let v : Net.Space μ := h.localRow hx hs
  have hv : RealizesRow X v := h.local_value hx hs
  change ‖v‖ ≤ 1
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq,hv.inner hv,pair_self]
  have hh (ω : Field 2) : X.apply ω ^ 2 ≤ (1:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) _
  exact (integral_mono hs (integrable_const _) hh).trans_eq (by simp)

end Chart

theorem square_of_bound (μ : FieldLaw 2) (h : ∀ ω, |X.apply ω| ≤ 1) : X.square μ := by
  have hh : MemLp X.apply 2 μ.toMeasure :=
    MemLp.of_bound X.continuous_apply.aestronglyMeasurable 1 <|
      Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω
  exact hh.integrable_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
