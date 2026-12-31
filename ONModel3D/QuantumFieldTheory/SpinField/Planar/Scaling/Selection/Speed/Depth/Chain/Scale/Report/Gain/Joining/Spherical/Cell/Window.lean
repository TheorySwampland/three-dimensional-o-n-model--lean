module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Definition

/-! The anchor of a single magnetic component is a fixed punctured window times one scalar, including when the conformal exponent varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Multiple.Expansion.Window (Word placeTest placeTest_apply)
open Uniqueness.Rank.Radial.Wall.Read (atom)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {ψ : RealTest}

def multiplier (Δ : ℝ) : ℝ := Sphere.quarter.val^(Δ-3)

def leg (ψ : RealTest) := ((Sphere.magnetic ψ).anchor 3).test ()

theorem place_leg (ψ : RealTest) (Δ : ℝ) :
    ((Sphere.magnetic ψ).anchor Δ).test () = multiplier Δ • leg ψ := by
  apply SchwartzMap.ext
  intro z
  change placeTest Δ Sphere.quarter 0 (placeTest Δ Sphere.unit Sphere.corner ψ) z =
    multiplier Δ * placeTest 3 Sphere.quarter 0 (placeTest 3 Sphere.unit Sphere.corner ψ) z
  simp only [placeTest_apply,show Sphere.unit.val = 1 from rfl,Real.one_rpow,
    sub_self,Real.rpow_zero,one_mul,multiplier]

def single (h : (Sphere.magnetic ψ).localCell) : Word where
  n := 1
  l := fun _ => 0
  f := fun _ => leg ψ
  valid := by
    have ht := h.inside 3 ()
    refine ⟨fun _ => ht.1.1,fun _ x hx => ⟨ht.1.nonzero hx,?_⟩,
      fun a b hab => (hab (Subsingleton.elim a b)).elim⟩
    exact (Stress.Geometry.interaction_radius x).symm.trans_lt (ht.2 _ hx)

def image (K : Kernel 2) (Δ : ℝ) (h : (Sphere.magnetic ψ).localCell) : Hall K Δ :=
  multiplier Δ • (single h).vector (magneticExtension K) Δ

theorem placed (s : Data Q K Δ) (h : (Sphere.magnetic ψ).localCell)
    (hm : (Sphere.magnetic ψ).square Q) :
    record (hm.anchor s.covariance h.1) = multiplier Δ •
      Window.placed s.products Δ 0 Sphere.unit (atom (single h)) := by
  apply Lp.ext
  refine (record_ae _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [Law.product_ae s.products
    ((atom (single h)).val.place Δ Sphere.unit 0).tests] with ω he
  rw [Pi.smul_apply,Window.placed,Window.raw,he]
  change ω (componentTest (N := 2) 0 (((Sphere.magnetic ψ).anchor Δ).test ())) =
    multiplier Δ * ∏ _ : Fin 1, ω (componentTest (N := 2) 0
      (placeTest Δ Sphere.unit 0 (leg ψ)))
  rw [place_leg,Sphere.place_unit,Fin.prod_univ_one,← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro z
  exact (smul_smul (multiplier Δ) (leg ψ z) (EuclideanSpace.single (0 : Fin 2) (1:ℝ))).symm

theorem anchored_image (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (h : (Sphere.magnetic ψ).localCell) (hm : (Sphere.magnetic ψ).square Q) :
    anchored s hg h hm = image K Δ h := by
  let a := atom (single h)
  have hp : Window.placed s.products Δ 0 Sphere.unit a ∈ Inner Q 0 Sphere.unit := by
    rw [Inner,placed_total s]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self a))
  let P : Inner Q 0 Sphere.unit := ⟨_,hp⟩
  have he : (⟨_,inside_unit hg (h.inside Δ) (hm.anchor s.covariance h.1)⟩ :
      Inner Q 0 Sphere.unit) = multiplier Δ • P := Subtype.ext (placed s h hm)
  unfold anchored read image
  rw [he,map_smul,inward_single s 0 Sphere.unit P a rfl]
  exact congrArg (multiplier Δ • ·) (Window.radial_eq s.conformal
    (show a.val.valid from (single h).valid))

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
