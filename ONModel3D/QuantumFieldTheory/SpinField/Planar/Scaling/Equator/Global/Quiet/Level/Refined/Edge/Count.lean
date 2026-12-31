module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The alternating intervals yield a linear count of controlled switches; both endpoint signs are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

variable {u l b a : ℝ} {f : ℝ → ℝ} {S T : Set ℝ} {i m n : ℕ}

theorem toll_paint (N : Network G) (d : Exterior P Z u) (hS : Stair a (2*u) f)
    (ht : Local G (8*u) h) (hl : 0 < l) (hb : |b| ≤ 8*u*l)
    (he : T = S ∪ Icc l (2*l))
    (hw : ∀ x ∈ buffer l, x ∉ Icc l (2*l) → paint f S x = b) :
    toll G P Z (paint f T) ≤ toll G P Z (paint f S) + 2*ENNReal.ofReal (rate h) :=
  toll_step N d hl hb (hS.loss d.pos S).1 (hS.mono d.pos (by rw [he]; exact subset_union_left))
    (hS.loss d.pos S).2 (hS.loss d.pos T).2 (paint_switch f he hw) ht

theorem toll_even (N : Network G) (d : Exterior P Z u) (hS : Stair a (2*u) f)
    (ht : Local G (8*u) h) (ha : 0 < a) (n : ℕ) :
    toll G P Z (paint f (even a n)) ≤ (2*n:ℝ≥0∞) * ENNReal.ofReal (rate h) := by
  induction n with
  | zero =>
    have he : paint f (even a 0) = 0 := by
      funext x
      simp [paint,even]
    rw [he,toll,neg_zero,fare,chargeAt_self]
    exact zero_le
  | succ i ih =>
    have h₀ := d.pos
    have hl := span_pos ha i
    refine (toll_paint N d hS ht hl (b := 0) (by rw [abs_zero]; positivity)
      (even_step a i) ?_).trans ((add_le_add ih le_rfl).trans_eq ?_)
    · intro x hx _
      exact indicator_of_notMem (even_clear ha hx) f
    · push_cast
      ring

theorem toll_filled (N : Network G) (d : Exterior P Z u) (hS : Stair a (2*u) f)
    (ht : Local G (8*u) h) (ha : 0 < a) (hm : m ≤ n) :
    toll G P Z (paint f (filled a (n+1) m)) ≤
      ((2*(n+1) + 2*m):ℝ≥0∞) * ENNReal.ofReal (rate h) := by
  induction m with
  | zero =>
    have he : filled a (n+1) 0 = even a (n+1) := by ext; simp [filled]
    rw [he]
    simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,mul_zero,add_zero] using
      toll_even N d hS ht ha (n+1)
  | succ i ih =>
    have h₀ := d.pos
    have hl := span_pos ha i
    let b := 2*u*(3/2*span a (i+1))
    have hb : |b| ≤ 8*u*(2*span a i) := by
      unfold b
      rw [span_next,abs_of_pos (by positivity)]
      linarith only [mul_pos h₀ hl]
    refine (toll_paint N d hS ht (by positivity) hb (filled_step a (n+1) i) ?_).trans
      ((add_le_add (ih (by omega)) le_rfl).trans_eq ?_)
    · intro x hx hn
      have hx' := filled_cover ha hm hx
      rw [filled_step] at hx'
      rw [paint,indicator_of_mem (hx'.resolve_right hn)]
      exact hS.level _ x (buffer_level ha hx)
    · push_cast
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
