module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A differentiable family of bounded lattice readings. Uniform
bounds on a compact parameter interval justify taking the derivative
inside the free expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed

structure Tangent (X D : ℝ → Observable) : Prop where
  value : ∀ t, Measurable (X t)
  slope : ∀ t, Measurable (D t)
  has : ∀ t σ, HasDerivAt (fun s => X s σ) (D t σ) t
  bound : ∃ C ≥ 0, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ σ, |X t σ| ≤ C ∧ |D t σ| ≤ C

namespace Tangent

variable {X D Y E : ℝ → Observable} {A : Observable}

theorem constant (hA : IsBoundedObservable A) : Tangent (fun _ => A) (fun _ => 0) := by
  obtain ⟨C, hC⟩ := hA.2
  exact ⟨fun _ => hA.1, fun _ => measurable_const, fun t σ => hasDerivAt_const t (A σ),
    |C|, abs_nonneg _, fun _ _ σ => ⟨(hC σ).trans (le_abs_self C), by simp⟩⟩

theorem mul (h : Tangent X D) (k : Tangent Y E) :
    Tangent (fun t => X t * Y t) (fun t => D t * Y t + X t * E t) := by
  refine ⟨fun t => (h.value t).mul (k.value t), fun t =>
    ((h.slope t).mul (k.value t)).add ((h.value t).mul (k.slope t)),
    fun t σ => (h.has t σ).mul (k.has t σ), ?_⟩
  obtain ⟨B, hB, hb⟩ := h.bound
  obtain ⟨C, hC, hc⟩ := k.bound
  refine ⟨B*C+B*C, by positivity, fun t ht σ => ?_⟩
  obtain ⟨hx, hd⟩ := hb t ht σ
  obtain ⟨hy, he⟩ := hc t ht σ
  simp only [Pi.mul_apply, Pi.add_apply]
  constructor
  · rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) hB).trans (le_add_of_nonneg_right (by positivity))
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hd hy (abs_nonneg _) hB) (mul_le_mul hx he (abs_nonneg _) hB)

theorem sub (h : Tangent X D) (k : Tangent Y E) :
    Tangent (fun t => X t - Y t) (fun t => D t - E t) := by
  refine ⟨fun t => (h.value t).sub (k.value t), fun t => (h.slope t).sub (k.slope t),
    fun t σ => (h.has t σ).sub (k.has t σ), ?_⟩
  obtain ⟨B, hB, hb⟩ := h.bound
  obtain ⟨C, hC, hc⟩ := k.bound
  refine ⟨B+C, by positivity, fun t ht σ => ?_⟩
  obtain ⟨hx, hd⟩ := hb t ht σ
  obtain ⟨hy, he⟩ := hc t ht σ
  exact ⟨(abs_sub _ _).trans (add_le_add hx hy), (abs_sub _ _).trans (add_le_add hd he)⟩

theorem neg (h : Tangent X D) : Tangent (fun t => -X t) (fun t => -D t) := by
  refine ⟨fun t => (h.value t).neg, fun t => (h.slope t).neg, fun t σ => (h.has t σ).neg, ?_⟩
  simpa only [Pi.neg_apply, abs_neg] using h.bound

theorem exponential (h : Tangent X D) :
    Tangent (fun t σ => exp (X t σ)) (fun t σ => exp (X t σ) * D t σ) := by
  refine ⟨fun t => (h.value t).exp, fun t => (h.value t).exp.mul (h.slope t),
    fun t σ => (h.has t σ).exp, ?_⟩
  obtain ⟨C, hC, hc⟩ := h.bound
  refine ⟨exp C + exp C * C, by positivity, fun t ht σ => ?_⟩
  obtain ⟨hx, hd⟩ := hc t ht σ
  have he := exp_le_exp.mpr ((le_abs_self _).trans hx)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact ⟨he.trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul he hd (abs_nonneg _) (exp_pos _).le).trans (le_add_of_nonneg_left (exp_pos _).le)⟩

theorem bounded (h : Tangent X D) : IsBoundedObservable (X 0) ∧ IsBoundedObservable (D 0) := by
  obtain ⟨C, _, hc⟩ := h.bound
  have hb := hc 0 ⟨neg_one_lt_zero.le, zero_le_one⟩
  exact ⟨⟨h.value _, C, fun σ => (hb σ).1⟩, h.slope _, C, fun σ => (hb σ).2⟩

theorem integral (h : Tangent X D) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    HasDerivAt (fun s => ∫ σ, X s σ ∂ν.toMeasure) (∫ σ, D 0 σ ∂ν.toMeasure) 0 := by
  obtain ⟨C, _, hc⟩ := h.bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := X) (F' := D)
    (bound := fun _ => C) (Icc_mem_nhds neg_one_lt_zero zero_lt_one)
    (Eventually.of_forall fun t => (h.value t).aestronglyMeasurable)
    (h.bounded.1.integrable ν) (h.slope _).aestronglyMeasurable
    (Eventually.of_forall fun σ t ht => (Real.norm_eq_abs _).trans_le (hc t ht σ).2)
    (integrable_const _) (Eventually.of_forall fun σ t _ => h.has t σ)).2

end Tangent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
