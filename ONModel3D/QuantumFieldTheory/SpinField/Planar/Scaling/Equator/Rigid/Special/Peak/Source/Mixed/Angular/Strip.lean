module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Axis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith

/-! Two null translations with opposite real times give a holomorphic
matrix coefficient on a horizontal strip. Positive heat margins allow
these coefficients to be patched on increasing strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Set Complex
open scoped Topology InnerProductSpace
open UniqueCFT.Diamond.Domain (TubeAxis vertical)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : ℂ} {r : ℝ}

private theorem act_differentiable (A : TubeAxis H) {f : ℂ → H}
    (ha : 0 < (vertical r + z).im) (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun w => A.act (vertical r + w) (f w)) z := by
  let g := fun w => vertical r + w
  have hg : DifferentiableAt ℂ g z := (hasDerivAt_id' z).differentiableAt.const_add _
  have hv := (((A.upper (f z)).hol.differentiableAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds ha)).comp z hg).hasDerivAt
  have hu := hf.hasDerivAt
  have ht : Tendsto (fun h : ℂ => g (z+h)) (𝓝[≠] 0)
      (𝓝[{w : ℂ | 0 ≤ w.im}] (g z)) := by
    have hl : Tendsto (fun h : ℂ => z+h) (𝓝[≠] 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add
        (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℂ)) (s := {0}ᶜ) tendsto_id)
    have hd := hg.continuousAt.tendsto.comp hl
    refine tendsto_nhdsWithin_iff.mpr ⟨hd,?_⟩
    exact (hd.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds ha)).mono
      fun h hh => (show 0 < (g (z+h)).im from hh).le
  apply HasDerivAt.differentiableAt
    (f' := A.act (g z) (deriv f z) + deriv (fun w => A.act (g w) (f z)) z)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv hu ⊢
  refine ((A.tendsto_apply ha.le ht hu).add hv).congr fun h => ?_
  simp only [Function.comp_apply, g, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

def rayValue (A B : TubeAxis H) (x : H) (r : ℝ) (z : ℂ) : ℂ :=
  ⟪x,A.act (vertical r + z) (B.act (vertical r - z) x)⟫_ℂ

theorem ray_hol (A B : TubeAxis H) (x : H) (r : ℝ) :
    AnalyticOnNhd ℂ (rayValue A B x r) {z | |z.im| < r} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_im.abs continuous_const)
  intro z hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |z.im| < r from hz)
  have ha : 0 < (vertical r + z).im := by simp; linarith
  have hb : 0 < (vertical r - z).im := by simpa using sub_pos.mpr h₂
  have hf : DifferentiableAt ℂ (fun w => B.act (vertical r - w) x) z :=
    ((B.upper x).hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hb)).comp z
        ((hasDerivAt_id' z).differentiableAt.const_sub _)
  exact ((innerSL ℂ x).differentiableAt.comp z
    (act_differentiable A ha hf)).differentiableWithinAt

theorem ray_bound (A B : TubeAxis H) (x : H) (hz : |z.im| < r) :
    ‖rayValue A B x r z‖ ≤ ‖x‖^2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  have ha : 0 ≤ (vertical r + z).im := by simp; linarith
  have hb : 0 ≤ (vertical r - z).im := by simpa using sub_nonneg.mpr h₂.le
  rw [sq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((A.contract ha _).trans (B.contract hb _)) (norm_nonneg _))

private theorem strip_unique {f g : ℂ → ℂ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < r}) (hg : AnalyticOnNhd ℂ g {z | |z.im| < r})
    (h : ∀ t : ℝ, f t = g t) : EqOn f g {z | |z.im| < r} := by
  have hs : Convex ℝ {z : ℂ | |z.im| < r} := by
    simp only [abs_lt]
    exact (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hs.isPreconnected (show (0:ℂ) ∈
    {z | |z.im| < r} by simpa using hr) (ht.frequently (Eventually.frequently (Eventually.of_forall h)))

theorem strip_glue (f : ℝ → ℂ → ℂ)
    (hf : ∀ r ∈ Ioo (0:ℝ) 1, AnalyticOnNhd ℂ (f r) {z | |z.im| < r})
    (h : ∀ r ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, f r t = f s t) :
    AnalyticOnNhd ℂ (fun z => f ((1 + |z.im|)/2) z) {z | |z.im| < 1} := by
  intro z hz
  change |z.im| < 1 at hz
  let r := (1 + |z.im|)/2
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold r; linarith [abs_nonneg z.im],by unfold r; linarith⟩
  have he : |z.im| < r := by unfold r; linarith
  refine (hf r hr z he).congr ?_
  filter_upwards [(isOpen_lt continuous_im.abs continuous_const).mem_nhds he] with w hw
  have hw' : |w.im| < r := hw
  let s := (1 + |w.im|)/2
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold s; linarith [abs_nonneg w.im],by unfold s; linarith [hr.2]⟩
  have hw'' : |w.im| < s := by unfold s; linarith [hr.2]
  have hu := strip_unique (f := f r) (g := f s) (lt_min hr.1 hs.1)
    (fun v hv => hf r hr v (lt_min_iff.mp (show |v.im| < min r s from hv)).1)
    (fun v hv => hf s hs v (lt_min_iff.mp (show |v.im| < min r s from hv)).2) (h r hr s hs)
  exact hu (show w ∈ {z : ℂ | |z.im| < min r s} from lt_min hw' hw'')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
