module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Slabs which can be glued up to bounded errors, seen in a Hilbert space
with the action of the integer time shifts. The increments at the two ends
of a slab agree up to an error, are added along time, and are bounded once
increments on disjoint time intervals have pairings bounded below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : ℕ} {E : ℝ}

/-- Slabs h of integer length, glued along the time shifts U. -/
structure Glued (U : ℤ → H →ₗᵢ[ℝ] H) (h : ℕ → H) (s : ℕ) (E : ℝ) : Prop where
  zero : ∀ x, U 0 x = x
  add : ∀ m n x, U (m+n) x = U m (U n x)
  glue : ∀ a b, s ≤ a → s ≤ b → a+b ≤ 8*s → ‖h (a+b) - h a - U a (h b)‖ ≤ E

/-- The increment of a slab at its upper end. -/
def upper (U : ℤ → H →ₗᵢ[ℝ] H) (h : ℕ → H) (s l : ℕ) : H := h (s+l) - U l (h s)

/-- The increment of a slab at its lower end, moved to the same place. -/
def lower (U : ℤ → H →ₗᵢ[ℝ] H) (h : ℕ → H) (s l : ℕ) : H := U (-s) (h (s+l) - h s)

variable {U : ℤ → H →ₗᵢ[ℝ] H} {h : ℕ → H}

namespace Glued

variable (g : Glued U h s E)

include g

theorem error_nonneg : 0 ≤ E := (norm_nonneg _).trans (g.glue s s le_rfl le_rfl (by omega))

omit g in
theorem move (m : ℤ) (x y : H) : ⟪U m x,U m y⟫_ℝ = ⟪x,y⟫_ℝ := (U m).inner_map_map x y

theorem upper_lower {l : ℕ} (hl : l ≤ 4*s) : ‖upper U h s l - lower U h s l‖ ≤ 2*E := by
  have h₁ := g.glue s (s+l) le_rfl (by omega) (by omega)
  have h₂ := g.glue (s+l) s (by omega) le_rfl (by omega)
  rw [show s+l+s = s+(s+l) by omega] at h₂
  have e : U s (upper U h s l - lower U h s l) =
      (h (s+(s+l)) - h (s+l) - U ((s+l : ℕ):ℤ) (h s)) - (h (s+(s+l)) - h s - U s (h (s+l))) := by
    rw [map_sub,upper,lower,map_sub,← g.add,← g.add,add_neg_cancel,g.zero]
    push_cast
    abel
  rw [← (U s).norm_map,e]
  exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

theorem upper_near {l : ℕ} (hl : s ≤ l) (hl' : l ≤ 7*s) : ‖upper U h s l - h l‖ ≤ E := by
  have h₁ := g.glue l s hl le_rfl (by omega)
  rw [add_comm l s] at h₁
  rw [show upper U h s l - h l = h (s+l) - h l - U l (h s) by unfold upper; abel]
  exact h₁

theorem upper_add {a b : ℕ} (hab : a+b ≤ 4*s) :
    ‖upper U h s (a+b) - upper U h s a - U a (upper U h s b)‖ ≤ 4*E := by
  have h₁ := g.glue (s+a) (s+b) (by omega) (by omega) (by omega)
  have h₂ := g.glue s (s+(a+b)) le_rfl (by omega) (by omega)
  rw [show s+a+(s+b) = s+(s+(a+b)) by omega] at h₁
  let r := upper U h s (a+b) - U a (upper U h s b)
  have e₀ : r = h (s+(a+b)) - U a (h (s+b)) := by
    simp only [r,upper,map_sub]
    rw [← g.add]
    push_cast
    abel
  have e : U s (lower U h s a - r) = (h (s+(s+(a+b))) - h s - U s (h (s+(a+b)))) -
      (h (s+(s+(a+b))) - h (s+a) - U ((s+a : ℕ):ℤ) (h (s+b))) := by
    rw [e₀,map_sub,map_sub,lower,← g.add,← g.add,add_neg_cancel,g.zero]
    push_cast
    abel
  have h₃ : ‖lower U h s a - r‖ ≤ 2*E := by
    rw [← (U s).norm_map,e]
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])
  have h₄ := g.upper_lower (show a ≤ 4*s by omega)
  rw [show upper U h s (a+b) - upper U h s a - U a (upper U h s b) =
    -((upper U h s a - lower U h s a) + (lower U h s a - r)) by simp only [r]; abel,norm_neg]
  exact (norm_add_le _ _).trans (by linarith only [h₃,h₄])

theorem split_near {a b : ℕ} (hab : a+b = s) :
    ‖h s - (upper U h s a + U a (upper U h s b))‖ ≤ 5*E := by
  have h₁ := g.upper_near le_rfl (show s ≤ 7*s by omega)
  have h₂ := g.upper_add (a := a) (b := b) (by omega)
  rw [hab] at h₂
  rw [show h s - (upper U h s a + U a (upper U h s b)) = (upper U h s s - upper U h s a - U a (upper U h s b)) -
    (upper U h s s - h s) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

omit g in
theorem close {x y x' y' : H} {A : ℝ} (hx : ‖x-x'‖ ≤ A) (hy : ‖y-y'‖ ≤ A) (hn : ‖x'‖ ≤ ‖y‖+A) :
    ⟪x',y'⟫_ℝ - A*(2*‖y‖+A) ≤ ⟪x,y⟫_ℝ := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hx
  have e : ⟪x,y⟫_ℝ = ⟪x',y'⟫_ℝ + ⟪x-x',y⟫_ℝ + ⟪x',y-y'⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right]
    ring
  have h₁ := (abs_le.mp ((abs_real_inner_le_norm (x-x') y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y)))).1
  have h₂ := (abs_le.mp ((abs_real_inner_le_norm x' (y-y')).trans
    (mul_le_mul hn hy (norm_nonneg _) (add_nonneg (norm_nonneg _) hA)))).1
  rw [e]
  nlinarith only [h₁,h₂]

/-- Slabs on disjoint intervals. -/
def Separated (U : ℤ → H →ₗᵢ[ℝ] H) (h : ℕ → H) (s : ℕ) (E : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ 4*s → b ≤ 4*s → ∀ n : ℕ,
    -(224 * E * (‖upper U h s s‖+4*E)) ≤ ⟪lower U h s a,U (a+n) (upper U h s b)⟫_ℝ

/-- The unit of all errors. -/
def unit (h : ℕ → H) (s : ℕ) (E : ℝ) : ℝ := E * (‖h s‖+E)

theorem unit_nonneg : 0 ≤ unit h s E :=
  mul_nonneg g.error_nonneg (add_nonneg (norm_nonneg _) g.error_nonneg)

variable (hp : Separated U h s E)

include hp

theorem lower_pair {a b : ℕ} (ha : a ≤ 4*s) (hb : b ≤ 4*s) (n : ℕ) :
    -(1120 * unit h s E) - 2*E*‖upper U h s b‖ ≤ ⟪upper U h s a,U (a+n) (upper U h s b)⟫_ℝ := by
  have hE := g.error_nonneg
  have h₁ := hp a b ha hb n
  have h₂ : ‖upper U h s s‖ ≤ ‖h s‖+E := by
    have := g.upper_near le_rfl (show s ≤ 7*s by omega)
    have h' := norm_add_le (upper U h s s - h s) (h s)
    rw [sub_add_cancel] at h'
    linarith only [this,h']
  have h₃ : |⟪upper U h s a - lower U h s a,U (a+n) (upper U h s b)⟫_ℝ| ≤ 2*E*‖upper U h s b‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(U _).norm_map]
    exact mul_le_mul_of_nonneg_right (g.upper_lower ha) (norm_nonneg _)
  rw [inner_sub_left] at h₃
  have h₄ := (abs_le.mp h₃).1
  have h₅ := mul_le_mul_of_nonneg_left h₂ hE
  have h₆ : 0 ≤ E*‖h s‖ := mul_nonneg hE (norm_nonneg _)
  have h₇ : 0 ≤ E*E := mul_nonneg hE hE
  unfold unit
  nlinarith only [h₁,h₄,h₅,h₆,h₇]

theorem upper_bound {l : ℕ} (hl : l ≤ 4*s) : ‖upper U h s l‖ ≤ 50 * (‖h s‖+E) := by
  have hE := g.error_nonneg
  have hM := norm_nonneg (h s)
  have double (a : ℕ) (ha : s ≤ a) (ha' : a+a ≤ 8*s) : ‖h (a+a)‖ ≤ 2*‖h a‖+E := by
    have h₁ := g.glue a a ha ha ha'
    have h₂ := norm_add₃_le (a := h (a+a) - h a - U a (h a)) (b := h a) (c := U a (h a))
    rw [show h (a+a) - h a - U a (h a) + h a + U a (h a) = h (a+a) by abel,(U a).norm_map] at h₂
    linarith only [h₁,h₂]
  have h₁ := double s le_rfl (by omega)
  have h₂ := double (s+s) (by omega) (by omega)
  have h₃ := g.upper_near (show s ≤ s+s+(s+s) by omega) (by omega)
  have h₄ : ‖upper U h s (s+s+(s+s))‖ ≤ 4*‖h s‖+4*E := by
    have h' := norm_add_le (upper U h s (s+s+(s+s)) - h (s+s+(s+s))) (h (s+s+(s+s)))
    rw [sub_add_cancel] at h'
    linarith only [h',h₁,h₂,h₃]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hl
  have h₅ := g.upper_add (a := l) (b := m) (by omega)
  rw [show l+m = s+s+(s+s) by omega] at h₅
  have h₆ : ‖upper U h s l + U l (upper U h s m)‖ ≤ 4*‖h s‖+8*E := by
    have h' := norm_sub_le (upper U h s (s+s+(s+s))) (upper U h s (s+s+(s+s)) - upper U h s l - U l (upper U h s m))
    rw [show upper U h s (s+s+(s+s)) - (upper U h s (s+s+(s+s)) - upper U h s l - U l (upper U h s m)) =
      upper U h s l + U l (upper U h s m) by abel] at h'
    linarith only [h',h₄,h₅]
  have h₇ := g.lower_pair hp hl (show m ≤ 4*s by omega) 0
  rw [Nat.cast_zero,add_zero] at h₇
  have h₈ := norm_add_sq_real (upper U h s l) (U l (upper U h s m))
  rw [(U l).norm_map] at h₈
  have h₉ := pow_le_pow_left₀ (norm_nonneg _) h₆ 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  unfold unit at h₇
  nlinarith only [h₇,h₈,h₉,sq_nonneg (‖upper U h s m‖ - 2*E),hE,hM,mul_nonneg hE hM,mul_nonneg hE hE,
    mul_nonneg hM hM]

/-- The pairing of two increments on disjoint intervals. -/
theorem pair {a b : ℕ} (ha : a ≤ 4*s) (hb : b ≤ 4*s) (n : ℕ) :
    -(1220 * unit h s E) ≤ ⟪upper U h s a,U (a+n) (upper U h s b)⟫_ℝ := by
  have h₁ := g.lower_pair hp ha hb n
  have h₂ := mul_le_mul_of_nonneg_left (g.upper_bound hp hb) (show 0 ≤ 2*E by linarith only [g.error_nonneg])
  unfold unit at h₁ ⊢
  linarith only [h₁,h₂]

end Glued

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
