module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Tangent
import Mathlib.Tactic.FunProp

/-! The local inverse to multiplication expresses the differential
at every point in terms of the one at the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

namespace Relations

open Change (pull denominator pull_smooth)

private theorem positive (g : Parameter) : 0 < denominator g g := by
  simp [denominator,Change.offset]

private theorem centre (g : Parameter) : pull g g = 0 := by
  simpa only [product_zero] using Change.right (g := g) (q := 0) (by simp [factor])

theorem regular (h : Relations U V l)
    (hu : DifferentiableAt ℝ (fun t => U t x) 0)
    (hd : DifferentiableAt ℝ (fun t => l t x) 0)
    (hk : DifferentiableAt ℝ (fun t => opposite U V t x) 0) :
    ContDiff ℝ 1 (path U V l x) := by
  let A := fderiv ℝ (path U V l x) 0
  let B (g : Parameter) := fderiv ℝ (pull g) g
  let L (g : Parameter) := (h.motion.value g).restrictScalars ℝ
  have hc : Continuous B := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    exact ((pull_smooth (positive g)).fderiv
      (contDiffAt_id (n := 0) (x := g)) (by simp)).continuousAt
  have hm (g : Parameter) : HasFDerivAt (path U V l x) ((L g).comp (A.comp (B g))) g := by
    have hb : HasFDerivAt (pull g) (B g) g :=
      (((pull_smooth (positive g)).comp (f := fun q => (g,q)) g
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have ha : HasFDerivAt (path U V l x) A (pull g g) := by
      rw [centre]
      exact (h.differentiable hu hd hk).hasFDerivAt
    refine ((L g).hasFDerivAt.comp g (ha.comp g hb)).congr_of_eventuallyEq ?_
    have hd' : ContinuousAt (denominator g) g := by
      unfold denominator Change.offset
      fun_prop
    filter_upwards [hd'.eventually (lt_mem_nhds (positive g))] with q hq
    have hf : 0 < factor g (pull g q) := by rw [Change.pull_factor hq]; exact inv_pos.mpr hq
    change transport U V l q x = (transport U V l g * transport U V l (pull g q)) x
    rw [h.multiply hf,Change.left hq]
  refine contDiff_one_iff_fderiv.mpr ⟨fun g => (hm g).differentiableAt,?_⟩
  rw [funext fun g => (hm g).fderiv]
  refine continuous_clm_apply.mpr fun z => ?_
  exact h.forward.comp (continuous_id.prodMk
    (A.continuous.comp (hc.clm_apply continuous_const)))

end Relations

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
