module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window

/-! Test windows of mass one about the center of a physical ball.
The error against an exterior observation is controlled by radial
norm, independently of the ordinary norm of the test window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical QFTInfra.Foundation Stress
open Filter MeasureTheory Metric
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field Letter.Packet.Field.Plane
open Stress.Fusion.Odd
open Stress.Multiple.Expansion.Window (Block Valid window placeTest placeTest_apply
  placeTest_support placeTest_compact)
open Stress.Shear.Net.Window (Atom radial_eq interior_of_valid placed_total)
open Speed.Depth.Radial.Magnetic.Spin (leg leg_ae)
open Selection.Return.Local.Response (UniformMoment)
open Vertex (unit)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ δ ε : ℝ} (w : Radial.System Q Δ)

local notation "K" => normalizedKernel Q
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

structure Localized (x : Point 2) (δ : ℝ) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  positive : ∀ y, 0 ≤ f y
  mass : (∫ y, f y) = 1
  near : ∀ y ∈ tsupport ⇑f, dist y x < δ

theorem leg_moment (i : Fin 2) (f : RealTest) :
    UniformMoment Q (fun _ => ⇑(leg w i f)) := by
  intro p hp
  refine ⟨lpNorm (leg w i f) p μ,fun _ => ⟨?_,le_rfl⟩⟩
  rw [memLp_congr_ae (leg_ae w i f)]
  let g : SpinTest 2 := componentTest i f
  have h := Shear.Net.Law.integrable_power w.regular.products g p
  have hm : AEStronglyMeasurable (fun ω : Field 2 => ω g) μ :=
    (continuous_eval_const g).aestronglyMeasurable
  have hp₀ : 0 < p := by omega
  refine (integrable_norm_rpow_iff (p := (p : ENNReal)) hm (by positivity)
    (by simp)).mp ?_
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,norm_pow] using h.norm

theorem place_leg (x : Point 2) (i : Fin 2) {f : Fin 1 → RealTest} (hf : Valid f) :
    ∃ F : Radial.interior Q x unit, F.val = leg w i (placeTest Δ unit x (f 0)) ∧
      Radial.inward w x unit F =
        window (magneticExtension K) Δ (fun _ : Fin 1 => i) f := by
  let a : Atom := ⟨(⟨1,fun _ => i,f⟩ : Block),interior_of_valid hf⟩
  let X := Shear.Net.Window.placed w.regular.products Δ x unit a
  have hx : X ∈ Radial.interior Q x unit := by
    rw [Radial.interior,placed_total w.regular w.moments Δ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))
  refine ⟨⟨X,hx⟩,?_,?_⟩
  · change Shear.Net.Window.raw w.regular.products
      (⟨1,fun _ => i,placeTest Δ unit x ∘ f⟩ : Block) = _
    have he : placeTest Δ unit x ∘ f = fun _ => placeTest Δ unit x (f 0) :=
      funext fun j => congrArg (placeTest Δ unit x ∘ f) (Subsingleton.elim j 0)
    rw [he]
    rfl
  rw [Radial.inward_single w x unit _ a rfl]
  exact radial_eq w.geometry.conformal hf

theorem approximate_leg (x : Point 2) (i : Fin 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ f : RealTest, Localized x δ f ∧ ∃ F : Radial.interior Q x unit,
      F.val = leg w i f ∧ dist (Radial.inward w x unit F) (Magnet.state K Δ i) < ε := by
  obtain ⟨f,hf,hp,hm,hn,he⟩ := bump w i hδ hε
  obtain ⟨F,hF,hr⟩ := place_leg w x i hf
  let g := placeTest Δ unit x (f 0)
  have hg (y : Point 2) : g y = f 0 (y-x) := by
    have h := Stress.Multiple.Expansion.Window.placeTest_image Δ unit x (f 0) (y-x)
    change placeTest Δ unit x (f 0) ((1:ℝ) • (y-x)+x) = (1:ℝ)^(Δ-3)*f 0 (y-x) at h
    rwa [one_smul,sub_add_cancel,Real.one_rpow,one_mul] at h
  refine ⟨g,⟨placeTest_compact Δ unit x (hf.compact 0),fun y => (hp (y-x)).trans_eq (hg y).symm,?_,?_⟩,
    F,hF,by rwa [hr]⟩
  · simp only [hg]
    rw [integral_sub_right_eq_self,hm]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := placeTest_support Δ unit x (hf.compact 0) hy
  change dist ((1:ℝ) • z+x) x < δ
  rw [one_smul,dist_eq_norm,add_sub_cancel_right]
  simpa only [dist_zero_right] using hn z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
