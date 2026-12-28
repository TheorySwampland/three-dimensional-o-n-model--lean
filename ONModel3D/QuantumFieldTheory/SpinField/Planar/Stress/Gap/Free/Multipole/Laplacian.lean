module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Ward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell

/-!
# Passing from coordinate derivatives to the Newton Laplacian
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}

theorem second_unique {u : ℝ → ℝ} {a b : ℝ} (h : Second u a) (h' : Second u b) : a = b := by
  obtain ⟨v,hv,ha⟩ := h
  obtain ⟨w,hw,hb⟩ := h'
  have he : v =ᶠ[𝓝 0] w := (hv.and hw).mono fun _ hu => hu.1.unique hu.2
  exact ha.deriv.symm.trans (he.deriv_eq.trans hb.deriv)

theorem laplacian_eq {a : ℝ} (hf : ContDiffAt ℝ 2 f x) (ht : TraceAt f x a) :
    laplacian f x = a := by
  obtain ⟨p,hp,rfl⟩ := ht
  unfold OrderedPhase.Newton.laplacian OrderedPhase.Newton.divField
  refine Finset.sum_congr rfl fun i _ => second_unique ?_ (hp i)
  have hd : ContDiffAt ℝ 1 (OrderedPhase.Newton.slope f i) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine ⟨fun t => slope f i (x + t • basis i),?_,
    hd.differentiableAt_one.hasFDerivAt.hasLineDerivAt _⟩
  have hu : Tendsto (fun t : ℝ => x + t • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • basis i) by fun_prop).tendsto 0
  filter_upwards [hu.eventually (hf.eventually (by simp))] with t ht
  have he : HasDerivAt (fun a : ℝ => x + a • basis i) (basis i) t := by
    simpa using! ((hasDerivAt_id' t).smul_const (basis i)).const_add x
  exact (ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t he

theorem shifted_laplacian {a : Space} {S : Finset Space}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {A : Grading.Action W}
    {F : Space → W →ₗ[ℝ] ℝ} {w : W} (hw : A.laplace w = 0)
    (h : Ward A S F) (hx : a+x ∉ S)
    (hc : ContDiffAt ℝ 2 (fun t => F (a+t) w) x) :
    laplacian (fun t => F (a+t) w) x = 0 :=
  laplacian_eq hc (TraceAt.translate a (h.trace hx hw))

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
