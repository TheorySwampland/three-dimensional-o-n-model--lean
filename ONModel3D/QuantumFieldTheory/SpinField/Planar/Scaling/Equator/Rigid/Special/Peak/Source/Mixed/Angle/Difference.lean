module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Definition
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Opposite real increments match the positive translation kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {z : ℂ}

theorem quadratic (h : AnalyticAt ℂ f z) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ ∀ᶠ w in 𝓝 0,
      f (z+w) = f z + w*deriv f z + w^2/2*deriv (deriv f) z + w^3*g w := by
  have ht : AnalyticAt ℂ (fun w => f (z+w)) 0 :=
    (show AnalyticAt ℂ f (z+0) by rwa [add_zero]).comp
      (analyticAt_const.add analyticAt_id)
  obtain ⟨g,hg,he⟩ := ht.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨g,hg.continuousAt,he.mono ?_⟩
  intro w hw
  refine hw.trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial,smul_eq_mul,
    iteratedDeriv_comp_const_add,iteratedDeriv_succ,iteratedDeriv_zero]

theorem difference (h : AnalyticAt ℂ f z) :
    Tendsto (fun t : ℝ => (2*f z - f (z+t) - f (z-t)) / (t:ℂ)^2)
      (𝓝[>] 0) (𝓝 (-deriv (deriv f) z)) := by
  obtain ⟨g,hg,he⟩ := quadratic h
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hn : Tendsto (fun t : ℝ => -(t:ℂ)) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  have hu := (ht.mul ((hg.tendsto.comp hn).sub (hg.tendsto.comp ht))).sub_const (deriv (deriv f) z)
  rw [zero_mul,zero_sub] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually he,hn.eventually he,self_mem_nhdsWithin] with t h₁ h₂ h₃
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (show 0 < t from h₃).ne'
  simp only [Function.comp_apply] at *
  rw [sub_eq_add_neg z,h₁,h₂]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
