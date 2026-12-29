module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Envelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! Smooth families with a common support box and their spatial and parameter derivatives. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Squeeze


abbrev Plane := ℝ × ℝ
abbrev Row := Plane → ℝ

structure Box (δ L : ℝ) (F : Row) : Prop where
  width : 0 < δ
  size : 0 < L
  regular : ∀ z : Plane, |z.1| < δ → ContDiffAt ℝ ∞ F z
  away : ∀ z : Plane, |z.1| < δ → L < |z.2| → F z = 0

noncomputable def dir (v : Plane) (F : Row) (z : Plane) : ℝ := fderiv ℝ F z v

noncomputable def axis (F : Row) : Row := dir (1,0) F
noncomputable def space (F : Row) : Row := dir (0,1) F
noncomputable def flow (F : Row) (z : Plane) := -(F z + z.2*space F z)

variable {δ L a : ℝ} {F : Row}

theorem calibration (q : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ δ L, Box δ L (fun z => squeeze q z.1 g z.2) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let R := max C 0 + 1
  have hr : 0 < R := by unfold R; linarith only [le_max_right C 0]
  have hs (z) (hz : R ≤ |z|) : g z = 0 := by
    by_contra he
    have hh : z ∈ tsupport g := subset_tsupport g (show z ∈ Function.support g from he)
    have ht : |z| ≤ C := (Real.norm_eq_abs _).symm.trans_le (hC z hh)
    exact (lt_add_one (max C 0)).not_ge ((hz.trans ht).trans (le_max_left ..))
  refine ⟨(4*R)⁻¹,2*R,by positivity,by positivity,fun z hz => ?_,fun z hz hy => ?_⟩
  · exact squeeze_smooth q hr hs hg hz.le z.2
  · exact squeeze_support q hr hs hz.le _ hy.le

namespace Box

theorem directional (h : Box δ L F) (v : Plane) : Box δ L (dir v F) := by
  refine ⟨h.width,h.size,fun z hz => ?_,fun z hz hy => ?_⟩
  · exact ((h.regular z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  · have ha : ContinuousAt (fun x : Plane => |x.1|) z := by fun_prop
    have hx : ContinuousAt (fun x : Plane => |x.2|) z := by fun_prop
    have he : F =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [ha.eventually (gt_mem_nhds hz), hx.eventually (lt_mem_nhds hy)] with x hu hv
      exact h.away x hu hv
    rw [dir,he.fderiv_eq]
    simp

theorem horizontal (h : Box δ L F) : Box δ L (axis F) := h.directional _

theorem spatial (h : Box δ L F) : Box δ L (space F) := h.directional _

theorem dilate (h : Box δ L F) : Box δ L (flow F) := by
  refine ⟨h.width,h.size,fun z hz => ?_,fun z hz hy => ?_⟩
  · exact ((h.regular z hz).add (contDiffAt_snd.mul (h.spatial.regular z hz))).neg
  · simp only [flow,h.away z hz hy,h.spatial.away z hz hy,mul_zero,add_zero,neg_zero]

theorem first (h : Box δ L F) (ha : |a| < δ) (x : ℝ) :
    HasDerivAt (fun u => F (u,x)) (axis F (a,x)) a := by
  have he : HasDerivAt (fun u => (u,x)) (1,0) a := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const x a)).hasDerivAt
  exact ((h.regular (a,x) ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a he

theorem second (h : Box δ L F) (ha : |a| < δ) (x : ℝ) :
    HasDerivAt (fun y => F (a,y)) (space F (a,x)) x := by
  have he : HasDerivAt (fun y => (a,y)) (0,1) x := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) a x).prodMk (hasFDerivAt_id x)).hasDerivAt
  exact ((h.regular (a,x) ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x he

theorem compact (h : Box δ L F) (ha : |a| < δ) :
    HasCompactSupport (fun x => F (a,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L))
  intro x hx
  rw [mem_Icc,← abs_le]
  exact le_of_not_gt fun hy => hx (h.away _ ha hy)

theorem smooth (h : Box δ L F) (ha : |a| < δ) : ContDiff ℝ ∞ (fun x => F (a,x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.regular (a,x) ha).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem integrable (h : Box δ L F) (ha : |a| < δ) : Integrable (fun x => F (a,x)) :=
  (h.smooth ha).continuous.integrable_of_hasCompactSupport (h.compact ha)

end Box

end Squeeze

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
