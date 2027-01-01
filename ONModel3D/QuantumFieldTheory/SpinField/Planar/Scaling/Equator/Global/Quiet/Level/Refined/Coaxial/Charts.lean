module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Pitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Sign

/-! The lower and upper fronts both satisfy the order rule in regular positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}

def tightness : ℝ := 1/10^100

structure Charts (E C β θ a b U u s t ε : ℝ) (g : Chart) (X Y : ℝ → Set ℂ)
    (Q : ℝ → Rigid) (T V M N : ℝ → ℝ) : Prop extends Packet E C β θ a b U u s t ε g X Y Q T V M N where
  normalized : Quantified E θ a tightness b U g Q
  positive : ∀ r ∈ widths, ∀ z ∈ Stack.last g r b U \ Stack.first g r b U,
    Stack.bearing g r z ∈ Icc s t →
      let x := physical θ Q r z
      x 1 ∈ Icc (-a+a/10^11) (a-a/10^11) ∧ ‖x-Stack.Portal.place a‖ ≤ a/10
  left : ∀ r ∈ widths, ∀ z : ℂ,
    let x := physical θ Q r z
    ‖x-near a (-a)‖ < a/10^30 → z ∉ probe g r b U ∧
      (z ∈ stage g r b U s ↔ z ∈ Stack.K g r (lead s a b))
  right : ∀ r ∈ widths, ∀ z : ℂ,
    let x := physical θ Q r z
    ‖x-near a a‖ < a/10^30 → z ∉ probe g r b U ∧
      (z ∈ stage g r b U s ↔ z ∈ Stack.K g r (trail t a b))
  behind : ∀ r ∈ widths, ∀ z ∈ probe g r b U,
    U ≤ |Stack.ordinate g r z| ∧
    |Stack.level g r z| ≤ 2*b*|Stack.ordinate g r z| ∧
    (u+|Stack.ordinate g r z|)^2/10^50 ≤ gap a (physical θ Q r z)

theorem unit (θ : ℝ) (Q : ℝ → Rigid) (r : ℝ) (z : ℂ) :
    ‖physical θ Q r z‖ = 1 := by
  rw [physical,(Q r).norm_map,Stack.Portal.lift,stereo_unit]

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem equations : Equation θ a tightness b U g Q :=
  h.normalized.equation h.large h.tilt h.move

theorem shifted_rule {I : Set ℝ} {f : ℝ → ℂ} {c j : ℝ}
    (ha : I ⊆ widths) (ht : ∀ r ∈ I, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) (hc : Regular a x) (hk : Allowed b c) (hj : j = 0 ∨ j = U) :
    Rule (steep a θ g) a x I (fun r => f r ∈ Stack.shifted g r c j) := by
  obtain ⟨F,hF,he⟩ := h.equations _ hk _ hj
  refine Rule.support h.toPacket.falling
    (regular_score h.toPacket.valid hx hc le_rfl (hF _ hx)) ha ?_
  intro r hr
  have hi := he r (ha hr) (f r)
  dsimp only at hi
  rw [ht _ hr] at hi
  exact hi

theorem stages {I : Set ℝ} {f : ℝ → ℂ}
    (ha : I ⊆ widths) (ht : ∀ r ∈ I, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) (hc : Regular a x) :
    Rule (steep a θ g) a x I (fun r => f r ∈ Stack.first g r b U) ∧
    Rule (steep a θ g) a x I (fun r => f r ∈ Stack.last g r b U) := by
  have hi (c : ℝ) (h₁ : Allowed b c) :
      Rule (steep a θ g) a x I (fun r => f r ∈ Stack.K g r c) := by
    simpa only [Stack.K,Stack.size,Stack.shifted,mul_zero,add_zero] using
      h.shifted_rule ha ht hx hc h₁ (Or.inl rfl)
  have hd : Rule (steep a θ g) a x I (fun r => f r ∈ g.disk r) := by
    refine (hi 0 (.inl rfl)).replace ?_
    intro r hr
    rw [Stack.K_zero g r (Stack.sites h.move h.wide (ha hr)).pos]
  have hl := (hi b (.inr (.inl rfl))).either (hd.both (h.shifted_rule ha ht hx hc
    (show Allowed b b from .inr (.inl rfl)) (Or.inr rfl)))
  exact ⟨(hi (-b) (.inr (.inr rfl))).both hl,hl⟩

theorem on_band (hr : r ∈ widths) (hd : Regular a (physical θ Q r z))
    (hz : z ∈ Stack.last g r b U \ Stack.first g r b U) :
    Band a (steep a θ g r) (physical θ Q r z) := by
  obtain ⟨hp,hq⟩ := h.stages (I := {r}) (f := fun _ => z) (singleton_subset_iff.mpr hr)
    (by rintro _ rfl; rfl) (unit θ Q r z) hd
  exact ⟨hq.inside _ rfl hz.1,hp.outside _ rfl hz.2⟩

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
