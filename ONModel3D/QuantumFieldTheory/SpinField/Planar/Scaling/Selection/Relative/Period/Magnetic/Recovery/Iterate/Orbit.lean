module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Sequence

/-! The tangent trajectory converges to the tangent fixed point.
The derivative recurrence needs only convergence at the base point
and summability of the powers of its limiting linear part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter
open scoped Topology

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Orbit (f : Z × E → E) (x : ℕ → Z → E) (a : Z → E) : Prop where
  orbit : ∀ k, AnalyticAt ℝ (x k) 0
  step : ∀ k, AnalyticAt ℝ f (0,x k 0)
  next : ∀ k, x (k+1) =ᶠ[𝓝 0] fun z => f (z,x k z)
  branch : AnalyticAt ℝ a 0
  near : AnalyticAt ℝ f (0,a 0)
  fixed : a =ᶠ[𝓝 0] fun z => f (z,a z)
  limit : Tendsto (fun k => x k 0) atTop (𝓝 (a 0))
  stable : Summable fun k : ℕ => ‖fiber f (0,a 0) ^ k‖

variable [CompleteSpace E] {f : Z × E → E} {x : ℕ → Z → E} {a : Z → E}

theorem Orbit.derivative (h : Orbit f x a) (v : Z) :
    Tendsto (fun k => fderiv ℝ (x k) 0 v) atTop (𝓝 (fderiv ℝ a 0 v)) := by
  let T (k) := fiber f (0,x k 0)
  let e (k) := fderiv ℝ f (0,x k 0) (v,0)
  have ht : Tendsto (fun k => (0,x k 0)) atTop (𝓝 ((0:Z),a 0)) :=
    tendsto_const_nhds.prodMk_nhds h.limit
  have hd := h.near.fderiv.continuousAt.tendsto.comp ht
  have hT : Tendsto T atTop (𝓝 (fiber f (0,a 0))) :=
    (((ContinuousLinearMap.compL ℝ E (Z × E) E).flip
      (ContinuousLinearMap.inr ℝ Z E)).continuous.tendsto _).comp hd
  have he : Tendsto e atTop (𝓝 (fderiv ℝ f (0,a 0) (v,0))) :=
    ((ContinuousLinearMap.apply ℝ E (v,(0:E))).continuous.tendsto _).comp hd
  exact Local.Limit.converge h.stable hT he
    (fun k => affine v (h.orbit k) (h.step k) (h.next k)) (affine v h.branch h.near h.fixed)

theorem Orbit.lifted (h : Orbit f x a) (v : Z) :
    Orbit (tangent f v) (fun k => lift v (x k)) (lift v a) where
  orbit k := analytic_lift v (h.orbit k)
  step k := analytic (h.step k) v _
  next k := chain v (h.orbit k) (h.step k) (h.next k)
  branch := analytic_lift v h.branch
  near := analytic h.near v _
  fixed := chain v h.branch h.near h.fixed
  limit := h.limit.prodMk_nhds (h.derivative v)
  stable := tangent_series h.near v _ h.stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
