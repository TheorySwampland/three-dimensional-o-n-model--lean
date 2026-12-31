module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.ApproachBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The right heat time may drift to a positive value as the diagonal
heat is removed. The result still holds in the uniform translation norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}
    (g : Germ R p κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z : H} {d : ℝ}

include hR hT hc hsym

theorem approach_uniform (hz : z ∈ orbit (time R)) (k : κ) (hd : 0 < d)
    (x : H) {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 d)) :
    TendstoUniformly (fun e => matrix g z (p (u e) x) k e)
      (boundary g z (p d x) k) (𝓝[>] 0) := by
  obtain ⟨f,hf,he⟩ := limit g hR hT hc hsym hz (hc.regular _ hd x) k
  rw [he]
  refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (show Tendsto (fun e => row g hR z (p (u e) x) k e) (𝓝[>] 0) (𝓝 f) from hf.congr_dist ?_)
  obtain ⟨C,_,hc'⟩ := preheated_bound g hR hT hc hsym hz k (half_pos hd)
  let v (b : ℝ) := p (b-d/2) x
  have hv : Tendsto (fun e => v (u e)) (𝓝[>] 0) (𝓝 (v d)) :=
    (Passage.heat_derivative hc (show 0 < d-d/2 by linarith) x).continuousAt.tendsto.comp
      (hu.sub_const _)
  have hl := ((tendsto_const_nhds (x := v d)).dist hv).const_mul C
  rw [dist_self,mul_zero] at hl
  have hp (b : ℝ) (hb : d/2 < b) : p (d/2) (v b) = p b x := by
    have h := DFunLike.congr_fun (hc.add (d/2) (b-d/2) (half_pos hd).le (sub_nonneg.mpr hb.le)) x
    rw [show d/2+(b-d/2) = b by ring] at h
    exact h.symm
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [Ioc_mem_nhdsGT one_pos,hu.eventually_const_lt (half_lt_self hd)] with e he' hu'
  have hh := ContinuousLinearMap.le_of_opNorm_le _ (hc' e he') (v d - v (u e))
  rw [map_sub,preheated_apply,preheated_apply,hp _ (half_lt_self hd),hp _ hu',
    ← dist_eq_norm,← dist_eq_norm] at hh
  exact hh

theorem approach (hz : z ∈ orbit (time R)) (k : κ) (hd : 0 < d) (x : H) :
    TendstoUniformly (fun e y => matrix g z (p (d-2*e) x) k e (0,y))
      (trace g z (p d x) k) (𝓝[>] 0) := by
  have hu : Tendsto (fun e : ℝ => d-2*e) (𝓝[>] 0) (𝓝 d) := by
    have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,sub_zero,id_eq] using (tendsto_const_nhds (x := d)).sub (h₀.const_mul 2)
  exact (approach_uniform g hR hT hc hsym hz k hd x hu).comp (fun y => (0,y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
