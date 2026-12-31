module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Order
import Mathlib.Tactic.Linarith

/-! A quarter turn of a matrix element of two angular words.
At the upper rim the inserted multiplier commutes with the test.
Moving it across there and repeating leaves a single word paired
with the quarter power of the test vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H →ₗᵢ[ℂ] H} {v w x x' y y' u : H} {A : H →L[ℂ] H} {θ : ℝ}

open scoped Real
variable {ι : Type*} {l k : List (ℝ × ι)} {s : ℝ}
    {W : List (ℝ × ι) → H} {V : ℝ → H}

structure Trace (U : ℝ → H →ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (W : List (ℝ × ι) → H)
    (V : ℝ → H) : Prop where
  start : ∀ (t : ℝ) z, ⟪U t (W []),A (U t z)⟫_ℂ = ⟪U (-t) (V 0),z⟫_ℂ
  swap : ∀ (t : ℝ) i l k,
    ⟪U t (W (l ++ [(π,i)])),A (U t (W k))⟫_ℂ =
    ⟪U t (W l),A (U t (W (k ++ [(π,i)])))⟫_ℂ
  reach : ∀ l s, 0 < s → Ordered l → Ordered (shift s l) →
    Reach (fun t => U t) (W l) (W (shift s l)) s
  power : ∀ θ s, θ ∈ Icc (0:ℝ) (π/2) → s ∈ Ioc (0:ℝ) θ →
    Reach (fun t => U t) (V (θ-s)) (V θ) s

namespace Trace

variable (h : Trace U A W V)
include h

private theorem step (hθ : θ ∈ Icc (0:ℝ) (π/2)) (hs : s ∈ Icc (0:ℝ) θ)
    (hl : Ordered l) (hk : After θ k) (hl' : Ordered (shift s l))
    (he : ∀ t : ℝ, ⟪U t (W (shift s l)),A (U t (W (shift (-s) k)))⟫_ℂ =
      ⟪U (-t) (V (θ-s)),w⟫_ℂ) :
    ∀ t : ℝ, ⟪U t (W l),A (U t (W k))⟫_ℂ = ⟪U (-t) (V θ),w⟫_ℂ := by
  rcases hs.1.eq_or_lt with hz|hp
  · subst s
    simpa only [neg_zero,shift_zero,sub_zero] using he
  have ho := shift_drop hk hs
  have hf : shift s (shift (-s) k) = k := by rw [shift_shift,neg_add_cancel,shift_zero]
  have hy := h.reach _ s hp ho (by rw [hf]; exact hk.1)
  rw [hf] at hy
  exact slide hp (h.reach _ s hp hl hl') hy (h.power _ _ hθ ⟨hp,hs.2⟩) he

theorem turn (hθ : θ ∈ Icc (0:ℝ) (π/2)) (hl : Before θ l) (hk : After θ k) :
    ∀ t : ℝ, ⟪U t (W l),A (U t (W k))⟫_ℂ = ⟪U (-t) (V θ),W (fold θ l k)⟫_ℂ := by
  suffices ∀ n : ℕ, l.length = n → ∀ t : ℝ,
      ⟪U t (W l),A (U t (W k))⟫_ℂ = ⟪U (-t) (V θ),W (fold θ l k)⟫_ℂ from
    this _ rfl
  intro n
  induction n generalizing θ l k with
  | zero =>
    intro hn
    obtain rfl := List.length_eq_zero_iff.mp hn
    refine h.step hθ ⟨hθ.1,le_rfl⟩ hl.1 hk hl.1 ?_
    rw [sub_self,fold_empty]
    exact fun t => h.start t _
  | succ n ih =>
    intro hn
    obtain hl₀|⟨L,⟨r,i⟩,hL⟩ := List.eq_nil_or_concat' l
    · simp [hl₀] at hn
    subst l
    have hs := before_last hl
    refine h.step hθ hs hl.1 hk (shift_last hl) ?_
    have ht : θ - (π-r) ∈ Icc (0:ℝ) (π/2) :=
      ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans hθ.2⟩
    have hc := after_append hk (by linarith only [hθ.2,Real.pi_pos]) hs i
    have hg : (shift (π-r) L).length = n := by simpa [shift] using hn
    intro t
    rw [shift_end,h.swap,ih ht (before_drop hl) hc hg t,fold_end]

theorem read (h₀ : ∀ z, U 0 z = z)
    (hl : Before (π/2) l) (hk : After (π/2) k) :
    ⟪W l,A (W k)⟫_ℂ = ⟪V (π/2),W (fold (π/2) l k)⟫_ℂ := by
  simpa only [neg_zero,h₀] using h.turn ⟨(half_pos Real.pi_pos).le,le_rfl⟩ hl hk 0

end Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
