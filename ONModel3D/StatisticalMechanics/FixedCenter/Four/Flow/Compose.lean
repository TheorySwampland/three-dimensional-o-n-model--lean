module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Family
import Mathlib.Tactic

/-! Chain rules for scalar functions and functions of finitely many
logarithmic parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Filter
open scoped Topology

variable {Q U : Type} [TopologicalSpace Q] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : Q × U} {f g : Q → U → ℝ}

namespace RegularAt

theorem comp (hf : RegularAt f p) {φ d : ℝ → ℝ}
    (hd : ∀ᶠ x in 𝓝 (f p.1 p.2), HasDerivAt φ (d x) x)
    (hc : ContinuousAt d (f p.1 p.2)) :
    RegularAt (fun q x => φ (f q x)) p := by
  have ht := hf.cont.tendsto.eventually hd
  refine ⟨(hd.self_of_nhds.continuousAt.comp (f := fun z : Q × U => f z.1 z.2) hf.cont),?_,fun v =>
    ((hc.comp (f := fun z : Q × U => f z.1 z.2) hf.cont).mul (hf.slope v)).congr ?_⟩
  · filter_upwards [hf.diff,ht] with z hz h'
    exact h'.differentiableAt.comp _ hz
  filter_upwards [hf.diff,ht] with z hz h'
  exact congrArg (fun L : U →L[ℝ] ℝ => L v)
    (h'.comp_hasFDerivAt z.2 hz.hasFDerivAt).fderiv.symm

theorem sqrt (hf : RegularAt f p) (h : 0 < f p.1 p.2) :
    RegularAt (fun q x => Real.sqrt (f q x)) p := by
  refine hf.comp (d := fun s => 1 / (2 * Real.sqrt s)) ?_ ?_
  · filter_upwards [lt_mem_nhds h] with x hx using Real.hasDerivAt_sqrt hx.ne'
  exact continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt)
    (mul_pos two_pos (Real.sqrt_pos.mpr h)).ne'

theorem log (hf : RegularAt f p) (h : f p.1 p.2 ≠ 0) :
    RegularAt (fun q x => Real.log (f q x)) p := by
  refine hf.comp (d := fun s => s⁻¹) ?_ (continuousAt_id.inv₀ h)
  filter_upwards [eventually_ne_nhds h] with x hx using Real.hasDerivAt_log hx

theorem inv (hf : RegularAt f p) (h : f p.1 p.2 ≠ 0) :
    RegularAt (fun q x => (f q x)⁻¹) p := by
  refine hf.comp (d := fun s => -(s ^ 2)⁻¹) ?_
    (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 h)).neg)
  filter_upwards [eventually_ne_nhds h] with x hx using hasDerivAt_inv hx

theorem div (hf : RegularAt f p) (hg : RegularAt g p) (h : g p.1 p.2 ≠ 0) :
    RegularAt (fun q x => f q x / g q x) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

variable {I : Type} [Fintype I] [DecidableEq I] {u : Q → U → I → ℝ}
    {F : Q → (I → ℝ) → ℝ} {D : Q → I → (I → ℝ) → ℝ}

theorem of_partial
    (hd : ∀ q i a, HasDerivAt (fun t => F q (Function.update a i t)) (D q i a) (a i))
    (hF : Continuous (fun z : Q × (I → ℝ) => F z.1 z.2))
    (hD : ∀ i, Continuous (fun z : Q × (I → ℝ) => D z.1 i z.2))
    (hu : ∀ i, RegularAt (fun q x => u q x i) p) :
    RegularAt (fun q x => F q (u q x)) p := by
  have h (q : Q) := Stiffness.Mark.hasFDerivAt_of_partial (f := F q) (D := D q)
    (hd q) (fun i => (hD i).comp (continuous_const.prodMk continuous_id))
  have ht : ContinuousAt (fun z : Q × U => (z.1,u z.1 z.2)) p :=
    continuous_fst.continuousAt.prodMk_nhds (continuousAt_pi.mpr fun i => (hu i).cont)
  have he : ∀ᶠ z in 𝓝 p, ∀ i, DifferentiableAt ℝ (fun x => u z.1 x i) z.2 :=
    eventually_all.mpr fun i => (hu i).diff
  refine ⟨hF.continuousAt.comp ht,?_,fun v => ?_⟩
  · filter_upwards [he] with z hz
    exact (h _ _).differentiableAt.comp z.2 (differentiableAt_pi.mpr hz)
  have hc : Continuous (fun x : I → ℝ => ∑ i, x i) := continuous_finsetSum _ fun i _ => continuous_apply i
  have hs : ContinuousAt (fun z : Q × U => fun i => D z.1 i (u z.1 z.2) *
      fderiv ℝ (fun x => u z.1 x i) z.2 v) p :=
    continuousAt_pi.mpr fun i => ((hD i).continuousAt.comp ht).mul ((hu i).slope v)
  refine (hc.continuousAt.comp hs).congr ?_
  filter_upwards [he] with z hz
  have ha : HasFDerivAt (u z.1)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (fun x => u z.1 x i) z.2) z.2 :=
    hasFDerivAt_pi.mpr fun i => (hz i).hasFDerivAt
  change (∑ i, D z.1 i (u z.1 z.2) * _) = fderiv ℝ (F z.1 ∘ u z.1) z.2 v
  rw [((h _ _).comp z.2 ha).fderiv]
  simp

end RegularAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
