module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Partial
import Mathlib.Tactic

/-! Continuous parameter dependence of differentiable scalar functions.
The base point is a parameter only. In particular the modulus of the
central coupling need not be differentiable at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Filter
open scoped Topology

variable {Q U : Type} [TopologicalSpace Q] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : Q × U} {f g : Q → U → ℝ}

structure RegularAt (f : Q → U → ℝ) (p : Q × U) : Prop where
  cont : ContinuousAt (fun z : Q × U => f z.1 z.2) p
  diff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (f z.1) z.2
  slope : ∀ v : U, ContinuousAt (fun z : Q × U => fderiv ℝ (f z.1) z.2 v) p

namespace RegularAt

theorem of_fixed {h : U → ℝ} (hc : ContDiff ℝ 1 h) (p : Q × U) :
    RegularAt (fun _ => h) p :=
  ⟨(hc.continuous.comp continuous_snd).continuousAt,
    Eventually.of_forall fun _ => hc.differentiable one_ne_zero _,
    fun _ => ((hc.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt.clm_apply
      continuousAt_const⟩

theorem parameter {h : Q → ℝ} (hc : Continuous h) (p : Q × U) :
    RegularAt (fun q _ => h q) p := by
  refine ⟨(hc.comp continuous_fst).continuousAt,
    Eventually.of_forall (fun _ => differentiableAt_const _), fun _ => ?_⟩
  simp only [fderiv_const_apply, zero_apply]
  exact continuousAt_const

theorem const (c : ℝ) (p : Q × U) : RegularAt (fun _ _ => c) p :=
  of_fixed contDiff_const p

theorem differentiable (h : RegularAt f p) : DifferentiableAt ℝ (f p.1) p.2 :=
  h.diff.self_of_nhds

theorem congr (h : RegularAt f p) (he : ∀ᶠ z in 𝓝 p, f z.1 z.2 = g z.1 z.2) :
    RegularAt g p := by
  have he' : ∀ᶠ z in 𝓝 p, f z.1 =ᶠ[𝓝 z.2] g z.1 := by
    filter_upwards [he.eventually_nhds] with z hz
    have ht : ContinuousAt (fun u => (z.1,u)) z.2 := by fun_prop
    exact ht.tendsto.eventually hz
  refine ⟨h.cont.congr he,?_,fun v => (h.slope v).congr ?_⟩
  · filter_upwards [h.diff,he'] with z hz h'
    exact hz.congr_of_eventuallyEq h'.symm
  filter_upwards [he'] with z hz
  rw [hz.fderiv_eq]

theorem add (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun q x => f q x + g q x) p := by
  refine ⟨hf.cont.add hg.cont,?_,fun v => ((hf.slope v).add (hg.slope v)).congr ?_⟩
  · filter_upwards [hf.diff,hg.diff] with z h k using h.add k
  filter_upwards [hf.diff,hg.diff] with z h k
  exact congrArg (fun L : U →L[ℝ] ℝ => L v) (fderiv_add h k).symm

theorem sub (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun q x => f q x - g q x) p := by
  refine ⟨hf.cont.sub hg.cont,?_,fun v => ((hf.slope v).sub (hg.slope v)).congr ?_⟩
  · filter_upwards [hf.diff,hg.diff] with z h k using h.sub k
  filter_upwards [hf.diff,hg.diff] with z h k
  exact congrArg (fun L : U →L[ℝ] ℝ => L v) (fderiv_sub h k).symm

theorem mul (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun q x => f q x * g q x) p := by
  refine ⟨hf.cont.mul hg.cont,?_,fun v =>
    ((hf.cont.mul (hg.slope v)).add (hg.cont.mul (hf.slope v))).congr ?_⟩
  · filter_upwards [hf.diff,hg.diff] with z h k using h.mul k
  filter_upwards [hf.diff,hg.diff] with z h k
  exact congrArg (fun L : U →L[ℝ] ℝ => L v) (fderiv_mul h k).symm

end RegularAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
