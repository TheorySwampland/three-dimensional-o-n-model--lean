module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward

/-! Compact moving scalar tests. After cell averaging, an arbitrarily
small multiple of one fixed positive bump dominates the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open Response.Cell (average_compact average_smooth
  compact_cube displacement)

structure Motion (g : ℕ → RealTest) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  support : ∀ n, HasCompactSupport ⇑(g n)
  uniform : ∃ p : RealTest, Collision.Window p ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ y, |g n y - f y| ≤ ε * p y

def averageTest (f : RealTest) (hf : HasCompactSupport ⇑f)
    (u r : ℝ) (x : Point 2) : RealTest :=
  u • SchwartzMap.compSubConstCLM ℝ x (Response.Cell.probe f hf r)

theorem averageTest_apply (f : RealTest) (hf : HasCompactSupport ⇑f)
    (u r : ℝ) (x y : Point 2) : averageTest f hf u r x y = u * Response.Cell.average f r (y-x) := rfl

theorem averageTest_compact {f : RealTest} (hf : HasCompactSupport ⇑f)
    (u r : ℝ) (x : Point 2) : HasCompactSupport ⇑(averageTest f hf u r x) :=
  ((average_compact hf r).comp_homeomorph (Homeomorph.subRight x)).smul_left
    (f := fun _ => u)

private theorem radius_of_average {f : RealTest} {R r : ℝ} {x y : Point 2}
    (hf : ∀ z ∈ tsupport ⇑f, ‖z‖ ≤ R) (h : Response.Cell.average f r (y-x) ≠ 0) :
    ‖y‖ ≤ R + |r| + ‖x‖ := by
  by_contra! hn
  refine h (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_restrict_mem compact_cube.measurableSet] with t ht
  apply image_eq_zero_of_notMem_tsupport
  intro he
  have h₃ := norm_sub_le (y-x+r • t) (r • t)
  rw [add_sub_cancel_right] at h₃
  exact hn.not_ge ((norm_le_norm_sub_add y x).trans
    (add_le_add (h₃.trans (add_le_add (hf _ he) (displacement ht r))) le_rfl))

private abbrev Params := ℝ × ℝ × Point 2

theorem averageTest_motion {f : RealTest} (hf : HasCompactSupport ⇑f)
    {u r : ℕ → ℝ} {x : ℕ → Point 2} {v : ℝ} {z : Point 2}
    (hu : Tendsto u atTop (𝓝 v)) (hr : Tendsto r atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 z)) :
    Motion (fun n => averageTest f hf (u n) (r n) (x n)) (averageTest f hf v 0 z) := by
  obtain ⟨R,hR,hf'⟩ := hf.isCompact.isBounded.exists_pos_norm_le
  let s := R + 1 + (‖z‖+1)
  have hs : 0 < s := by unfold s; positivity
  let b : ContDiffBump (0 : Point 2) := ⟨s,s+1,hs,lt_add_one _⟩
  refine ⟨averageTest_compact hf _ _ _,fun _ => averageTest_compact hf _ _ _,
    b.hasCompactSupport.toSchwartzMap b.contDiff,⟨b.hasCompactSupport,fun _ => b.nonneg⟩,?_⟩
  let p (n) : Params := (u n,r n,x n)
  let q : Params := (v,0,z)
  have hp : Tendsto p atTop (𝓝 q) := hu.prodMk_nhds (hr.prodMk_nhds hx)
  let F (w : Params × Point 2) := w.1.1 * Response.Cell.average f w.1.2.1 (w.2 - w.1.2.2)
  have hF : Continuous F := continuous_fst.fst.mul
    ((average_smooth f).continuous.comp (continuous_fst.snd.fst.prodMk
      (continuous_snd.sub continuous_fst.snd.snd)))
  have hh := ((isCompact_closedBall q 1).prod (isCompact_closedBall (0 : Point 2) s))
    |>.uniformContinuousOn_of_continuous hF.continuousOn
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp hh ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp δ hδ,Metric.tendsto_nhds.mp hp 1 one_pos,
    hx.norm.eventually_le_const (lt_add_one ‖z‖),hr.abs.eventually_le_const
      (show |(0:ℝ)| < 1 by simp)] with n hn hn' h₁ h₂ y
  change |u n * Response.Cell.average f (r n) (y - x n) - v * Response.Cell.average f 0 (y-z)| ≤ ε * b y
  by_cases hy : y ∈ Metric.closedBall (0 : Point 2) s
  · rw [b.one_of_mem_closedBall hy,mul_one,← Real.dist_eq]
    exact (hδ' (x := (p n,y)) ⟨hn'.le,hy⟩ (y := (q,y))
      ⟨Metric.mem_closedBall_self zero_le_one,hy⟩
      (by rw [Prod.dist_eq,dist_self]; exact max_lt hn hδ)).le
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have he : Response.Cell.average f (r n) (y-x n) = 0 := by
    by_contra h
    exact hy ((radius_of_average hf' h).trans (add_le_add (add_le_add le_rfl h₂) h₁))
  have he' : Response.Cell.average f 0 (y-z) = 0 := by
    by_contra h
    exact hy ((radius_of_average hf' h).trans
      (add_le_add (add_le_add le_rfl (by simp)) (le_add_of_nonneg_right zero_le_one)))
  rw [he,he',mul_zero,mul_zero,sub_zero,abs_zero]
  exact mul_nonneg hε.le b.nonneg

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
