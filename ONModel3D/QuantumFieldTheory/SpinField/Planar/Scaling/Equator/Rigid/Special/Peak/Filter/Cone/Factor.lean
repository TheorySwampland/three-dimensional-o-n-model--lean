module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive commuting factors of a heat inherit its strong
derivative domain. Approximation by a positive heat time avoids
an a priori assumption on the joint domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : ℝ → H →L[ℂ] H} {x y z v : H}

structure Branch (A : ℝ → H →L[ℂ] H) : Prop extends Initial A where
  add : ∀ s > 0, ∀ t > 0, ∀ x, A (s+t) x = A s (A t x)
  symmetric : ∀ t > 0, ∀ x y, ⟪x,A t y⟫_ℂ = ⟪A t x,y⟫_ℂ
  smooth : ∀ t > 0, ∀ x, ∃ y, Rate A (A t x) y

structure Split (C A B : ℝ → H →L[ℂ] H) : Prop where
  first : Branch A
  second : Branch B
  commute : ∀ s > 0, ∀ t > 0, ∀ x, A s (B t x) = B t (A s x)
  split : ∀ t > 0, ∀ x, C t x = A t (B t x)

theorem Rate.sub (h : Rate A x y) (h' : Rate A z v) : Rate A (x-z) (y-v) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using h.sum (h'.multiply (-1))

omit [InnerProductSpace ℂ H] in
private theorem exists_limit [CompleteSpace H] {f : ℝ → H}
    (h : ∀ ε > (0:ℝ), ∃ y, ∀ᶠ t in 𝓝[>] (0:ℝ), dist (f t) y < ε) :
    ∃ y, Tendsto f (𝓝[>] 0) (𝓝 y) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨y,hy⟩ := h (ε/2) (by positivity)
  refine ⟨Metric.ball y (ε/2),hy,?_⟩
  intro a ha b hb
  rw [Metric.mem_ball] at ha hb
  linarith [dist_triangle_right a b y]

namespace Split

variable (h : Split C A B)
include h

theorem swap : Split C B A where
  first := h.second
  second := h.first
  commute s hs t ht x := (h.commute t ht s hs x).symm
  split t ht x := (h.split _ ht x).trans (h.commute t ht t ht x)

theorem add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : H) :
    C (s+t) x = C s (C t x) := by
  rw [h.split _ hs, h.split _ ht, h.split _ (add_pos hs ht), h.first.add _ hs _ ht,
    h.second.add _ hs _ ht, h.commute _ ht _ hs]

theorem total (ha : Rate A x y) (hb : Rate B x z) : Rate C x (y+z) := by
  refine (ha.product hb h.first.toInitial).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.split t ht x).symm

theorem initial : Initial C where
  contract t ht x := by
    rw [h.split _ ht]
    exact (h.first.contract _ ht _).trans (h.second.contract _ ht _)
  strong x := by
    refine ((h.first.toInitial.combine h.second.toInitial).strong x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.split t ht x).symm

variable [CompleteSpace H]

theorem estimate {t : ℝ} (ht : 0 < t) (x : H) : ‖A t x-x‖ ≤ ‖C t x-x‖ := by
  rw [h.split t ht]
  have hp : 0 ≤ A t := positive_square (h.first.symmetric (t/2) (by positivity))
    (fun x => (congrArg (fun u => A u x) (add_halves t).symm).trans
      (h.first.add _ (by positivity) _ (by positivity) _))
  have hc : Commute (A t) (B t) := ContinuousLinearMap.ext (h.commute t ht t ht)
  exact difference_le hp (contraction_nonneg (h.first.symmetric t ht) (h.first.contract t ht))
    (contraction_nonneg (h.second.symmetric t ht) (h.second.contract t ht)) hc x

theorem rate (hx : Rate C x y) : ∃ z, Rate A x z := by
  refine exists_limit ?_
  intro ε hε
  have hs := ((Metric.tendsto_nhds.mp (h.initial.strong y)) (ε/2) (by positivity))
  obtain ⟨s,hpos,hsmall⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and hs).exists
  have h₀ : 0 < s := hpos
  have hp := hx.through (C s) fun t ht => by rw [← h.add h₀ ht, add_comm, h.add ht h₀]
  have hr := hx.sub hp
  obtain ⟨z,hz⟩ := h.first.smooth _ h₀ (B s x)
  rw [← h.split s h₀] at hz
  have hy : ‖y-C s y‖ < ε/2 := by rwa [← dist_eq_norm, dist_comm]
  unfold Rate at hr hz
  refine ⟨z,?_⟩
  filter_upwards [self_mem_nhdsWithin,hr.norm.eventually_lt_const hy,
    Metric.tendsto_nhds.mp hz (ε/2) (by positivity)] with t ht ht₁ ht₂
  refine (dist_triangle _ (t⁻¹ • (A t (C s x) - C s x)) _).trans_lt ?_
  refine (add_lt_add ?_ ht₂).trans_eq (add_halves ε)
  rw [dist_eq_norm, ← smul_sub]
  refine lt_of_le_of_lt ?_ ht₁
  rw [show A t x - x - (A t (C s x) - C s x) = A t (x-C s x) - (x-C s x) by rw [map_sub]; abel,
    norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.estimate ht _) (norm_nonneg _)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
