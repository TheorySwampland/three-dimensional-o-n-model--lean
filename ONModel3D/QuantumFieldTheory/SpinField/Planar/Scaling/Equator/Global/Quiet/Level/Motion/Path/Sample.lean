module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Sphere

/-! On the law, dilations and inversion act on every real ordered
product. The spatial coordinate interchange in the reconstruction
commutes with both transformations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real Topology
open Critical.Interaction hiding radius
open Planar.Recovery.Plane (space project halfSpace future past recordSpace)
open UniqueCFT (OrderedTest)
open FirstZero (RegularLaw)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)

variable {Q : FieldLaw 2} (hQ : RegularLaw Q) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw Q Δ) (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    {n : ℕ} {s : ℝ}

theorem swap_stretch (Δ : ℝ) (hs : 0 < s) (f : RealTest) :
    swapTest (stretch Δ hs f) = stretch Δ hs (swapTest f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [swapTest_apply,stretch_apply,stretch_apply,swapTest_apply,map_smul swapPoint]

theorem swap_radius (x : Point 2) : radius (swapPoint x) = radius x := by
  rw [radius,radius,Fin.sum_univ_three,Fin.sum_univ_three,swapPoint_zero,swapPoint_one,swapPoint_two]
  rw [add_right_comm]

theorem swap_good {f : RealTest} (hf : Good f) : Good (swapTest f) := by
  refine ⟨swapTest_compact hf.1,?_⟩
  rw [swapTest_support,mem_preimage,map_zero]
  exact hf.2

theorem swap_kelvin (Δ : ℝ) {f : RealTest} (hf : Good f) :
    swapTest (kelvin Δ f) = kelvin Δ (swapTest f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [swapTest_apply,kelvin_acts Δ f hf,kelvin_acts Δ _ (swap_good hf)]
  change radius (swapPoint x) ^ (2*Δ-6) * f ((radius (swapPoint x) ^ 2)⁻¹ • swapPoint x) =
    radius x ^ (2*Δ-6) * f (swapPoint ((radius x ^ 2)⁻¹ • x))
  rw [swap_radius,map_smul swapPoint]

theorem ordered_good (u : OrderedTest n) (i : Fin n) : Good (u.f i) :=
  ⟨u.compact i,fun h => lt_irrefl (0:ℝ) (u.positive i 0 h)⟩

theorem project_scale (hs : 0 < s) (l : Fin n → Fin 2) (u : OrderedTest n) :
    (scale_keeps hd hs).act (project Q (sampleWord hQ l u)) =
      project Q (sampleWord hQ l (Chart.dilate Δ hs u)) := by
  rw [Keeps.act_project]
  refine congrArg (project Q) (Lp.ext ?_)
  refine ((scale_keeps hd hs).lift_ae _).trans
    (((scale_keeps hd hs).preserving.quasiMeasurePreserving.ae_eq_comp (sampleWord_ae hQ l u)).trans
      (EventuallyEq.trans ?_ (sampleWord_ae hQ l (Chart.dilate Δ hs u)).symm))
  refine .of_forall fun ω => congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
  change scaleField Δ hs ω (componentTest (l i) (swapTest (u.f i))) =
    ω (componentTest (l i) (swapTest (stretch Δ (inv_pos.mpr hs) (u.f i))))
  erw [scaleField_apply,scale_component,swap_stretch]

theorem project_kelvin (l : Fin n → Fin 2) {u v : OrderedTest n}
    (he : ∀ i, v.f i = kelvin Δ (u.f i)) :
    (kelvinChange hc hm).act (project Q (sampleWord hQ l u)) = project Q (sampleWord hQ l v) := by
  have h := kelvin_pairs hc hm l (fun i => swapTest (u.f i))
    (fun i => swap_good (ordered_good u i)) (fun x => ((∏ i, x i : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun i _ => measurable_pi_apply i))
  refine (h.congr (sampleWord_ae hQ l u).symm
    (EventuallyEq.trans ?_ (sampleWord_ae hQ l v).symm)).project
  refine .of_forall fun ω => congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
  change ω (componentTest (l i) (kelvin Δ (swapTest (u.f i)))) =
    ω (componentTest (l i) (swapTest (v.f i)))
  rw [he,swap_kelvin Δ (ordered_good u i)]

/-- The Kelvin action measured in units of s. -/
def atRadius (hs : 0 < s) : UniqueCFT.Geometry.Wedge.Motion (space Q) :=
  let u := (scale_keeps hd hs).motion
  (u.symm.trans (kelvinChange hc hm).act).trans u

theorem atRadius_apply (hs : 0 < s) (x : space Q) :
    atRadius hd hc hm hs x = (scale_keeps hd hs).act
      ((kelvinChange hc hm).act ((scale_keeps hd hs).symm.act x)) := by
  have he : (scale_keeps hd hs).motion.symm x = (scale_keeps hd hs).symm.act x := by
    rw [LinearIsometryEquiv.symm_apply_eq,Keeps.motion_apply,Keeps.act_symm]
  change (scale_keeps hd hs).act ((kelvinChange hc hm).act ((scale_keeps hd hs).motion.symm x)) = _
  rw [he]

theorem atRadius_sample (hs : 0 < s) (l : Fin n → Fin 2) {u v : OrderedTest n}
    (he : ∀ i, v.f i = kelvin Δ (u.f i)) :
    atRadius hd hc hm hs (project Q (sampleWord hQ l (Chart.dilate Δ hs u))) =
      project Q (sampleWord hQ l (Chart.dilate Δ hs v)) := by
  rw [atRadius_apply,← project_scale hQ hd hs]
  have h : ∀ x, (scale_keeps hd hs).symm.act ((scale_keeps hd hs).act x) = x :=
    (scale_keeps hd hs).symm.act_symm
  rw [h,project_kelvin hQ hc hm l he,project_scale hQ hd hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
