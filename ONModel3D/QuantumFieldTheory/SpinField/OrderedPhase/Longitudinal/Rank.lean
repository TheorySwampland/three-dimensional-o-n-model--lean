module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FunProp

/-! Proportionality of two linear readings. The determinant of their
Gram matrix restricts to a real polynomial on each affine line. The
rank-two hypothesis then gives a single coefficient, also on the
kernel of the first reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter Set
open scoped Topology InnerProductSpace

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S T : E →ₗ[ℝ] V)

private theorem analytic_line_gram (u d : E) :
    AnalyticOnNhd ℝ
      (fun t : ℝ => (Matrix.gram ℝ ![S (u + t • d), T (u + t • d)]).det) univ := by
  have ha (A B : E →ₗ[ℝ] V) : AnalyticOnNhd ℝ
      (fun t : ℝ => ⟪A (u + t • d), B (u + t • d)⟫_ℝ) univ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    fun_prop
  simp only [Matrix.det_fin_two, Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((ha S S).mul (ha T T)).sub ((ha S T).mul (ha T S))

/-- It suffices that the line through one base point has the span
property for each direction and all sufficiently small parameters. -/
theorem not_linearIndependent_of_lines (u : E)
    (h : ∀ d : E, ∀ᶠ t : ℝ in 𝓝 0, T (u + t • d) ∈ Submodule.span ℝ {S (u + t • d)})
    (x : E) : ¬ LinearIndependent ℝ ![S x, T x] := by
  have he := (analytic_line_gram S T u (x-u)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (0 : ℝ))
  have hz : (Matrix.gram ℝ ![S x, T x]).det = 0 := by
    have hh : (Matrix.gram ℝ ![S (u + (1 : ℝ) • (x-u)), T (u + (1 : ℝ) • (x-u))]).det = 0 := by
      refine he ?_ (mem_univ 1)
      filter_upwards [h (x-u)] with t ht
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
      apply not_ne_iff.mp
      intro hn
      have hi := Matrix.linearIndependent_of_det_gram_ne_zero hn
      exact (linearIndependent_fin2.mp (LinearIndependent.pair_symm_iff.mp hi)).2 c hc
    simpa only [one_smul, add_sub_cancel] using hh
  exact fun hi => (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi) hz

private theorem same_scalar (h : ∀ x, ¬ LinearIndependent ℝ ![S x, T x])
    {a b : E} (hi : LinearIndependent ℝ ![S a, S b]) {c d : ℝ}
    (ha : c • S a = T a) (hb : d • S b = T b) : c = d := by
  have hn : S (a + b) ≠ 0 := by
    rw [map_add]
    intro he
    have hz := (LinearIndependent.pair_iff.mp hi 1 1 (by simpa only [one_smul] using he)).1
    exact one_ne_zero hz
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r • S (a+b) = T (a+b) := by
    by_contra! hne
    exact h _ ((LinearIndependent.pair_iff' hn).mpr hne)
  rw [map_add, smul_add, map_add, ← ha, ← hb] at hr
  obtain ⟨hc, hd⟩ := hi.eq_of_pair hr
  exact hc.symm.trans hd

/-- At a zero of S the Gram condition alone imposes no constraint.
Adding either of two independent witnesses forces the image under T
to lie on both witness lines. -/
theorem exists_common_scalar_of_dependent (h : ∀ x, ¬ LinearIndependent ℝ ![S x, T x])
    {a b : E} (hi : LinearIndependent ℝ ![S a, S b]) : ∃ γ : ℝ, T = γ • S := by
  have hm (x : E) (hx : S x ≠ 0) : ∃ c : ℝ, c • S x = T x := by
    by_contra! hne
    exact h x ((LinearIndependent.pair_iff' hx).mpr hne)
  have ha : S a ≠ 0 := hi.ne_zero 0
  have hb : S b ≠ 0 := hi.ne_zero 1
  obtain ⟨γ, hγ⟩ := hm a ha
  obtain ⟨δ, hδ⟩ := hm b hb
  have he := same_scalar S T h hi hγ hδ
  subst δ
  refine ⟨γ, ?_⟩
  ext x
  rw [LinearMap.smul_apply]
  by_cases hx : S x = 0
  · have aux (y : E) (hy : S y ≠ 0) (ht : γ • S y = T y) :
        ∃ c : ℝ, c • S y = T x := by
      obtain ⟨c, hc⟩ := hm (x+y) (by simpa only [map_add, hx, zero_add] using hy)
      rw [map_add, hx, zero_add, map_add, ← ht] at hc
      exact ⟨c-γ, by rw [sub_smul, hc, add_sub_cancel_right]⟩
    obtain ⟨s, hs⟩ := aux a ha hγ
    obtain ⟨t, ht⟩ := aux b hb hδ
    have hz := (hi.eq_zero_of_pair' (hs.trans ht.symm)).1
    rw [← hs, hz, zero_smul, hx, smul_zero]
  obtain ⟨c, hc⟩ := hm x hx
  suffices γ = c by rw [this, hc]
  by_cases hai : LinearIndependent ℝ ![S a, S x]
  · exact same_scalar S T h hai hγ hc
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s • S a = S x := by
    by_contra! hne
    exact hai ((LinearIndependent.pair_iff' ha).mpr hne)
  have hbi : LinearIndependent ℝ ![S b, S x] := by
    refine (LinearIndependent.pair_iff' hb).mpr fun t ht => ?_
    have hz := (hi.eq_zero_of_pair' (hs.trans ht.symm)).1
    exact hx (by rw [← hs, hz, zero_smul])
  exact same_scalar S T h hbi hδ hc

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {U : Set E}

theorem not_linearIndependent_of_open (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, T x ∈ Submodule.span ℝ {S x}) (x : E) :
    ¬ LinearIndependent ℝ ![S x, T x] := by
  obtain ⟨u, hu⟩ := hne
  refine not_linearIndependent_of_lines S T u (fun d => ?_) x
  have hc : Continuous (fun t : ℝ => u + t • d) := continuous_const.add
    (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => u + t • d) (𝓝 0) (𝓝 u) := by simpa using hc.tendsto 0
  exact (ht.eventually (ho.mem_nhds hu)).mono fun _ hx => h _ hx

theorem exists_common_scalar (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, T x ∈ Submodule.span ℝ {S x}) {a b : E}
    (hi : LinearIndependent ℝ ![S a, S b]) :
    ∃ γ : ℝ, T = γ • S :=
  exists_common_scalar_of_dependent S T (not_linearIndependent_of_open S T ho hne h) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
