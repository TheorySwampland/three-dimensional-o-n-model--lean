module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale

/-! Kelvin reflection reverses a dilation on the punctured record.
The relation for smooth tests extends to every magnetic vector by
measurable factorization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.Foundation
open Planar.Recovery.Plane (space halfSpace future past recordSpace)
open Planar.Recovery.Strong.Magnetic (Window record)
open Selection.Letter.Packet.Field.Plane.Vertex (offPole)
open Stress.Multiple.Expansion.Window (kelvin placeTest placeTest_apply)
open Transformation.Vector (project_lift project_good lift)
open Planar.Recovery.Layer.Match.Sphere (kelvin_scale rev)

variable {Q : FieldLaw 2} {Δ s : ℝ}

theorem project_scale_test (Δ : ℝ) (hs : 0 < s) (f : SpinTest 2) (i : Fin 2) :
    projectTest (N := 2) i (scaleTest Δ hs f) =
      placeTest Δ ⟨s,hs⟩ 0 (projectTest (N := 2) i f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [placeTest_apply,sub_zero]
  rfl

def scaleWindow (Δ : ℝ) (hs : 0 < s) (f : Window offPole) : Window offPole :=
  ⟨scaleTest Δ hs f.val,scaleTest_compact Δ hs f.property.1,
    Set.subset_compl_singleton_iff.mpr fun h =>
      Set.subset_compl_singleton_iff.mp f.property.2
        (by simpa only [smul_zero] using scaleTest_support Δ hs f.val h)⟩

theorem kelvin_scale_test (Δ : ℝ) (hs : 0 < s) (f : Window offPole) :
    (kelvinWindow Δ (scaleWindow Δ hs f)).val =
      scaleTest Δ (inv_pos.mpr hs) (kelvinWindow Δ f).val := by
  refine SchwartzMap.ext fun x => PiLp.ext fun i => ?_
  change Fin 2 at i
  have h : projectTest (N := 2) i (lift (kelvin Δ) (scaleTest Δ hs f.val)) =
      projectTest (N := 2) i (scaleTest Δ (inv_pos.mpr hs) (lift (kelvin Δ) f.val)) := by
    rw [project_lift,project_scale_test,project_scale_test,project_lift]
    exact kelvin_scale Δ ⟨s,hs⟩ (project_good f.property.1
      (Set.subset_compl_singleton_iff.mp f.property.2) i)
  exact DFunLike.congr_fun h x

variable (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q) (hs : 0 < s)

theorem invert_scale (x : space Q) :
    (kelvinChange hc hm).act ((scale_keeps hd hs).act x) =
      (scale_keeps hd hs).symm.act ((kelvinChange hc hm).act x) := by
  let d := scale_keeps hd hs
  let k := kelvinChange hc hm
  obtain ⟨g,hg,hx,hy⟩ := k.pairs_act x
  refine Subtype.ext (Lp.ext ((k.pairs_act (d.act x)).unique ?_))
  refine ⟨fun z => g (z ∘ scaleWindow Δ hs),
    hg.comp (Measurable.of_eval fun i => measurable_pi_apply _),?_,?_⟩
  · exact (d.lift_ae x.val).trans (d.preserving.quasiMeasurePreserving.ae_eq_comp hx)
  · refine (d.symm.lift_ae (k.act x).val).trans
      ((d.symm.preserving.quasiMeasurePreserving.ae_eq_comp hy).trans ?_)
    refine .of_forall fun w => congrArg g (funext fun f => ?_)
    exact congrArg w (kelvin_scale_test Δ hs f).symm
theorem scale_one (x : space Q) : (scale_keeps hd one_pos).act x = x := by
  have he (w : Field 2) : scaleField Δ one_pos w = w := by
    refine ContinuousLinearMap.ext fun f => congrArg w (show scaleTest Δ one_pos f = f from ?_)
    refine SchwartzMap.ext fun y => ?_
    rw [scaleTest_apply,Real.one_rpow,inv_one,one_smul,one_smul]
  refine Subtype.ext (Lp.ext (((scale_keeps hd one_pos).lift_ae x.val).trans ?_))
  exact .of_forall fun w => congrArg x.val (he w)

theorem scale_square (x : space Q) :
    (scale_keeps hd hs).act ((scale_keeps hd hs).act x) =
      (scale_keeps hd (sq_pos_of_pos hs)).act x := by
  let d := scale_keeps hd hs
  have he (w : Field 2) : scaleField Δ hs (scaleField Δ hs w) =
      scaleField Δ (sq_pos_of_pos hs) w := by
    refine ContinuousLinearMap.ext fun f => congrArg w
      (show scaleTest Δ hs (scaleTest Δ hs f) = scaleTest Δ (sq_pos_of_pos hs) f from ?_)
    refine SchwartzMap.ext fun y => ?_
    rw [scaleTest_apply,scaleTest_apply,scaleTest_apply,smul_smul,smul_smul,
      sq,Real.mul_rpow hs.le hs.le,mul_inv]
  refine Subtype.ext (Lp.ext ((d.lift_ae (d.lift x.val)).trans
    ((d.preserving.quasiMeasurePreserving.ae_eq_comp (d.lift_ae x.val)).trans
      (EventuallyEq.trans ?_ ((scale_keeps hd (sq_pos_of_pos hs)).lift_ae x.val).symm))))
  exact .of_forall fun w => congrArg x.val (he w)

theorem radius_product (x : space Q) :
    Path.atRadius hd hc hm hs (Path.atRadius hd hc hm one_pos x) =
      (scale_keeps hd (sq_pos_of_pos hs)).act x := by
  have h : (scale_keeps hd one_pos).symm.act x = x := by
    rw [← scale_one hd ((scale_keeps hd one_pos).symm.act x),Keeps.act_symm]
  rw [Path.atRadius_apply,Path.atRadius_apply,scale_one hd,h,← invert_scale hd hc hm hs,
    Change.act_twice,scale_square hd hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
