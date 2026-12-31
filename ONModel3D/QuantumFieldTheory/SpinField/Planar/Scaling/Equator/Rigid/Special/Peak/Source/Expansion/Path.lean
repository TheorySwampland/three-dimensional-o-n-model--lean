module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Convex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Convergence
import Mathlib.Tactic.Linarith

/-! Keep both apertures, the observation site and its two
optical lengths fixed along each affine segment. The direction
and the base source need only be tracked locally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical
open scoped Topology

structure Sites (u : Ultrafilter ℕ) (F : ℕ → Frame) (l v w : ℕ → ℝ) (z : ℕ → Site)
    (ω : ℕ → Point 2 → ℝ) (y : Point 2) (L : Point 2 → ℝ) : Prop where
  width : ∀ᶠ i in u, (F i).ρ = l i^2
  left : ∀ᶠ i in u, l i ≤ v i
  right : ∀ᶠ i in u, l i ≤ w i
  first : Tendsto v u (𝓝 0)
  second : Tendsto w u (𝓝 0)
  center : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)
  away : y ≠ 0
  origin : Tendsto (fun i => ω i 0) u (𝓝 (L 0))
  other : Tendsto (fun i => ω i ((F i).position (z i))) u (𝓝 (L y))

structure Along (u : Ultrafilter ℕ) (F : ℕ → Frame) (z : ℕ → Site)
    (B : ℝ) (f g : ℕ → Point 2 → ℝ) (p q : Point 2 → ℝ) : Prop where
  positive : ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1 → Decay.Applied B (affine (f i) (g i) t)
  start : tracks u f p
  direction : tracks u g q
  zero : Varies u f 0
  shift : Varies u g 0
  endpoint : Varies u f (fun i => (F i).position (z i))
  change : Varies u g (fun i => (F i).position (z i))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C t : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g ω : ℕ → Point 2 → ℝ} {y : Point 2} {p q L : Point 2 → ℝ}

namespace Along

variable (h : Along u F z B f g p q)

include h

theorem line (t : ℝ) :
    tracks u (fun i => affine (f i) (g i) t) (affine p q t) :=
  fun y' y₁ hy => (h.start y' y₁ hy).add ((h.direction y' y₁ hy).const_mul t)

theorem applied (ht : |t| ≤ 1) :
    ∀ᶠ i in u, Decay.Applied B (affine (f i) (g i) t) := h.positive.mono fun _ hi => hi t ht

theorem segment_limit (H : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a)) :
    ∃ M : ℝ, ∀ᶠ i in u, Segment (F i) (f i) (g i) B M := by
  have h₁ := (Decay.partition_limit A H.setup (h.applied abs_one.le) (h.line 1)).1
  have h₂ := (Decay.partition_limit A H.setup (h.applied (by norm_num)) (h.line (-1))).1
  have ht := h₁.add h₂
  refine ⟨Cloud.partition A (affine p q 1) + Cloud.partition A (affine p q (-1)) + 1,?_⟩
  filter_upwards [ht.eventually_le_const (lt_add_one _),h.positive,H.setup.smooth] with i hi he hs
  exact segment (by rw [H.setup.state]; exact H.setup.free) hs
    (fun t ht' => (he _ ht').compact.choose_spec.positive) hi

theorem pointwise (H : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hs : Sites u F l v w z ω y L) (ht : |t| ≤ 1) :
    Tendsto (fun i => (F i).pair (v i) (w i) (z i) (affine (f i) (g i) t) (ω i) / a i^2)
      u (𝓝 (compactPair A φ (affine p q t) L 0 y)) := by
  obtain ⟨_,ha,_,hh,_,hb,h₁⟩ := nearby h.zero h.shift
  obtain ⟨_,hc,_,hj,_,hd,h₂⟩ := nearby h.endpoint h.change
  obtain ⟨_,_,_,_,hp,hx,hy⟩ := Decay.endpoints H (h.applied ht) (h.line t)
    hs.center hs.away hs.origin hs.other (h₁.varies ha hh hb ht)
    (h₂.varies hc hj hd ht) hs.left hs.first hs.right hs.second
  exact (Decay.convergence A H.setup (h.applied ht) (h.line t) hs.center hs.away hp hx hy).1

end Along

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
