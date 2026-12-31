module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Thread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two chord widths keep the sampling markers clear of both transition points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector

open Real Set Filter MeasureTheory
open Latitude (widths belt)
open Refined.Stack (Bound)
open scoped ENNReal Topology

variable {u a U s t β K D B σ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ≥0∞}

/-- A traversal is priced separately at each latitude. -/
def Traversal (f : ℝ → ℝ → ℝ → ℝ≥0∞) :=
  ∀ s t u : ℝ, 0 ≤ s → s ≤ t → t ≤ u → u ≤ π →
    ∀ r ∈ widths, f s u r ≤ f s t r + f t u r

/-- A consecutive arc at distance comparable with u from an end,
including a possible terminal arc at the scale of the cutoff U. -/
structure Strip (U u s t : ℝ) : Prop where
  first : 0 ≤ s
  mono : s ≤ t
  last : t ≤ π
  short : t-s ≤ u
  close : t ≤ u ∨ π-s ≤ u
  far : u ≤ 2*U ∨ u/2 ≤ min s (π-t)

theorem Strip.sub (h : Strip U u s t) {s' t' : ℝ}
    (h₁ : s ≤ s') (h₂ : s' ≤ t') (h₃ : t' ≤ t) : Strip U u s' t' :=
  ⟨h.first.trans h₁,h₂,h₃.trans h.last,(sub_le_sub h₃ h₁).trans h.short,
    h.close.imp (h₃.trans ·) ((sub_le_sub_left h₁ π).trans ·),
    h.far.imp_right fun hh => hh.trans (min_le_min h₁ (sub_le_sub_left h₃ _))⟩

/-- The two possible marker choices keep each contact away from
the transition between a supporting circle and the reference circle. -/
def clear (a s : ℝ) := s ≤ a/10^8 ∨ 10^8*a ≤ s

structure Cell (U u s t a : ℝ) : Prop extends Strip U u s t where
  narrow : t-s ≤ a/10^8
  start : clear a s
  finish : clear a (π-t)

theorem combine (hf : Traversal f) (h : Strip U u s t) {v p q : ℝ}
    (ha : s ≤ v) (hb : v ≤ t) (hp : Bound p (f s v)) (hq : Bound q (f v t)) :
    Bound (p+q) (f s t) :=
  (hp.add hq).le le_rfl (hf _ _ _ h.first ha hb h.last)

theorem divide (hf : Traversal f) (ha : 0 < a) (hB : 0 ≤ B)
    (h₀ : ∀ s t : ℝ, Strip U u s t → t-s ≤ a → Bound B (f s t))
    (n : ℕ) (h : Strip U u s t) (hl : t-s ≤ ((n:ℝ)+1)*a) :
    Bound (((n:ℝ)+1)*B) (f s t) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul] at hl ⊢
    exact h₀ s t h hl
  | succ n ih =>
    rw [Nat.cast_succ] at hl ⊢
    by_cases ht : t-s ≤ a
    · exact (h₀ s t h ht).le (le_mul_of_one_le_left hB (le_add_of_nonneg_left (by positivity))) fun _ _ => le_rfl
    have hs : s ≤ s+a := le_add_of_nonneg_right ha.le
    have hu : s+a ≤ t := by linarith only [ht]
    have he := combine hf h hs hu
      (h₀ s (s+a) (h.sub le_rfl hs hu) (by linarith only))
      (ih (h.sub hs hu le_rfl) (by linarith only [hl]))
    exact he.le (le_of_eq (by ring)) fun _ _ => le_rfl

theorem two_sizes (hf : Traversal f) (ha : 0 < a) (ht : a ≤ 1/10^28)
    (hu : a ≤ u) (hB : 0 ≤ B) (h : Strip U u s t)
    (h₀ : ∀ s t : ℝ, Cell U u s t a → Bound B (f s t))
    (h₁ : ∀ s t : ℝ, Cell U u s t (10^18*a) → Bound B (f s t)) :
    Bound (2*10^8*u/a*B) (f s t) := by
  let d := a/10^8
  have hd : 0 < d := by unfold d; positivity
  have hi : ∀ s t : ℝ, Strip U u s t → t-s ≤ d → Bound B (f s t) := by
    intro x y he hl
    by_cases hₓ : 10^8*a ≤ x ∧ 10^8*a ≤ π-y
    · exact h₀ x y ⟨he,hl,.inr hₓ.1,.inr hₓ.2⟩
    unfold d at hl
    refine h₁ x y ⟨he,by linarith only [hl,ha],?_,?_⟩ <;> unfold clear <;>
      rcases not_and_or.mp hₓ with h'|h' <;>
      first | exact .inl (by linarith only [ha,h']) |
        exact .inr (by linarith only [pi_gt_three,hl,ht,h'])
  have hi' := divide hf hd hB hi ⌊u/d⌋₊ h
    (h.short.trans ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u/d))).le)
  refine hi'.le (mul_le_mul_of_nonneg_right ?_ hB) fun _ _ => le_rfl
  have hh := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (ha.le.trans hu) hd.le))
  rw [le_div_iff₀ ha]
  unfold d at hh ⊢
  linarith only [hh,hu,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector
