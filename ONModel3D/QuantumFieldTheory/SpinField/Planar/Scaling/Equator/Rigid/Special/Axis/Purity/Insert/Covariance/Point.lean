module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Orbit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Positivity

/-! A family of smooth tests of mass one recovers each heated field at
the origin. Thus its action on the vacuum determines all diagonal heat
insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial
open scoped Topology InnerProductSpace ContDiff

attribute [local instance] Conserve.volume_haar

private def windowBump (n : ℕ) : ContDiffBump (0 : ℝ × ℂ) :=
  let r : ℝ := 1/((n:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

private def mark (k : Fin 3) (n : ℕ) (j : Fin 3) : Radial.Test :=
  if j = k then
    ⟨(windowBump n).normed volume,(windowBump n).contDiff_normed,(windowBump n).hasCompactSupport_normed⟩
  else 0

private theorem mark_inside (k : Fin 3) (n : ℕ) : Inside (mark k n) := by
  intro j p hp
  by_cases he : j = k
  · rw [mark,ite_eq_left he] at hp
    have h : p ∈ tsupport ((windowBump n).normed volume) := subset_tsupport _ hp
    rw [(windowBump n).tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs] at h
    have hn : (windowBump n).rOut ≤ 1 := by
      change 1/((n:ℝ)+1) ≤ 1
      exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
    exact max_le_iff.mp (h.trans hn)
  rw [mark,ite_eq_right he] at hp
  exact (hp rfl).elim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {g f : Germ R heat (Fin 3)}

variable (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hc : Clock (time R) heat)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)

include hR in
private theorem concentrates (T : Fin 3 → H →L[ℂ] H) (k : Fin 3) (v : H) :
    Tendsto (fun n => smeared hR T (mark k n) v) atTop (𝓝 (T k v)) := by
  let F (p : ℝ × ℂ) := R p (T k (R (-p) v))
  have hf : Continuous F :=
    hR.joint.comp (continuous_id.prodMk ((T k).continuous.comp ((hR.strong v).comp continuous_neg)))
  have hb : Tendsto (fun n => (windowBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (ℝ × ℂ))) hb (hf.comp continuous_neg) 0
  have he : (F ∘ Neg.neg) 0 = T k v := by
    simp only [Function.comp_apply,F,neg_zero,hR.zero]
    rfl
  rw [he] at hl
  refine hl.congr fun n => ?_
  rw [smeared_apply,convolution_def]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [slice,ContinuousLinearMap.lsmul_apply,Function.comp_apply,zero_sub,neg_neg]
  rw [Finset.sum_eq_single k]
  · rw [mark,ite_eq_left rfl]
  · intro j _ hj
    rw [mark,ite_eq_right hj]
    exact zero_smul ℝ _
  · simp

include hR hT hc hsym in
/-- The heated action of a local Hermitian germ is determined by its vacuum vectors. -/
theorem vacuum_unique (hΩ : ∀ p, R p Ω = Ω) (hO : Regions R net Ω A B)
    (he : ∀ k a, 0 < a → g.op k a a Ω = f.op k a a Ω)
    (hg : g.Local net) (hr : g.Real) (hf : f.Local net) (ht : f.Real)
    (k : Fin 3) {a : ℝ} (ha : 0 < a) : g.op k a a = f.op k a a := by
  refine ContinuousLinearMap.ext fun v =>
    tendsto_nhds_unique_of_eventuallyEq (concentrates hR (fun j => g.op j a a) k v)
      (concentrates hR (fun j => f.op j a a) k v) (.of_forall fun n => ?_)
  exact DFunLike.congr_fun
    (smeared_equal hR hT hc hsym hΩ hO _ (mark_inside k n) he hg hr hf ht ha) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
