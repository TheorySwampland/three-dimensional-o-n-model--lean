module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Flow

/-! A contraction from ordinary magnetic observations in the unit ball
to radial states. Both entries of the reflection identity may be arbitrary
square-integrable rows of local measurements. -/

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

/-- The field and its ordinary radial kernel in a common magnetic unit. -/
structure Chart (μ : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop where
  regular : FirstZero.RegularLaw μ
  moments : RepresentsCompactMoments μ K
  covariance : ConformalLaw μ Δ
  conformal : (magneticExtension K).IsConformal (fun _ => Δ)
  bounded : BoundedOrbit (magneticExtension K) Δ

def word (a : Block) : Reading where
  index := Fin a.n
  color := a.l
  test := a.f
  rule z := ∏ i, z i
  continuous := continuous_finsetProd _ fun i _ => continuous_apply i

theorem word_inside {a : Block} (ha : Interior a) : (word a).inside := by
  refine fun i => ⟨ha.1 i,fun y hy => ?_⟩
  rw [Stress.Geometry.interaction_radius]
  exact ha.2 i y hy

theorem placed_word (hm : Collision.HasProducts μ) (Δ : ℝ) (a : Atom) :
    RealizesRow (word a.val) (placed hm Δ 0 unit a) := by
  rw [← Planar.Recovery.Layer.Match.Sphere.Row.shrink_unit (word a.val) Δ]
  exact Net.Law.product_ae hm (a.val.place Δ unit 0).tests

theorem reflected_word (hm : Collision.HasProducts μ) (Δ : ℝ) (a : Atom) :
    RealizesRow ((word a.val).invert Δ) (reflected hm Δ 0 unit a) := by
  rw [← Planar.Recovery.Layer.Match.Sphere.Row.shrink_unit ((word a.val).invert Δ) Δ]
  exact Net.Law.product_ae hm ((a.val.invert Δ).place Δ unit 0).tests

theorem local_mem (hr : FirstZero.RegularLaw μ) (hx : X.inside) (hs : X.square μ) :
    ∃ v : localSpace μ 0 unit.val, RealizesRow X (v : Net.Space μ) := by
  let f := fun i => componentTest (N := 2) (X.color i) (X.test i)
  have hf : ∀ i, Net.Inside 0 unit.val (f i) :=
    fun i => Net.Law.inside_component _ (hx i).1.1 (fun y hy => by
      rw [sub_zero]
      exact (hx i).2 y hy)
  have hm := (memLp_two_iff_integrable_sq X.continuous_apply.aestronglyMeasurable).mpr hs
  have hv := Net.Law.local_mem hr hf X.continuous.measurable hm
  exact ⟨⟨hm.toLp _,hv⟩,hm.coeFn_toLp⟩

namespace Chart

variable (h : Chart μ K Δ)

def contract : localSpace μ 0 unit.val →L[ℝ] Magnetic K Δ :=
  Net.Packet.linear (Net.Window.placed_total h.regular h.moments Δ 0 unit)
    (fun a : Atom => radial K Δ a.val)

theorem norm_contract (v : localSpace μ 0 unit.val) : ‖h.contract v‖ ≤ ‖v‖ :=
  Net.Packet.linear_norm (V := fun a : Atom => radial K Δ a.val)
    (Net.Window.placed_total h.regular h.moments Δ 0 unit)
    (Net.Window.reflected_isometry h.regular.products h.covariance 0 unit)
    (Net.Window.cross h.regular.products h.moments h.covariance h.conformal 0 unit) v

theorem cross (v : localSpace μ 0 unit.val) (b : Atom) :
    ⟪(v : Net.Space μ),reflected h.regular.products Δ 0 unit b⟫_ℝ =
      ⟪h.contract v,radial K Δ b.val⟫_ℝ := by
  have he := Net.Window.cross h.regular.products h.moments h.covariance h.conformal 0 unit
  exact Net.Packet.test (V := fun a : Atom => radial K Δ a.val)
    (Net.Window.placed_total h.regular h.moments Δ 0 unit)
    (Net.Window.reflected_isometry h.regular.products h.covariance 0 unit)
    he v (fun a => (he a b).symm)

theorem reflected_inner {u v : localSpace μ 0 unit.val} (hu : RealizesRow X (u : Net.Space μ))
    (hv : RealizesRow Y (v : Net.Space μ)) (hy : Y.good) :
    ⟪h.contract u,h.contract v⟫_ℝ =
      Planar.Recovery.Layer.Match.Sphere.Row.pair μ X (Y.invert Δ) := by
  obtain ⟨y,he⟩ := Uniqueness.Rank.Radial.Wall.row_vector (hv.square.invert h.covariance hy)
  rw [← hu.inner he]
  symm
  refine Net.Packet.test (V := fun a : Atom => radial K Δ a.val)
    (Net.Window.placed_total h.regular h.moments Δ 0 unit)
    (Net.Window.reflected_isometry h.regular.products h.covariance 0 unit)
    (Net.Window.cross h.regular.products h.moments h.covariance h.conformal 0 unit) u ?_
  intro a
  rw [(placed_word h.regular.products Δ a).inner he,real_inner_comm (h.contract v) _,
    ← h.cross, hv.inner (reflected_word h.regular.products Δ a),
    Planar.Recovery.Layer.Match.Sphere.Row.pair_invert h.covariance hy ((word_inside a.property).good.invert Δ),
    Planar.Recovery.Layer.Match.Sphere.Row.invert_invert (word_inside a.property).good,
    Planar.Recovery.Layer.Match.Sphere.Row.pair_symm]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
