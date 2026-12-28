module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Single
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single-term measurements for the three channels at a terminal
leg. Recover their mixed norms from scalar rays before summing over
the terminal positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries
open scoped Classical

variable {Ω : Type} {s : Finset Ω} {q : Ω → ℝ} {K a : ℝ} {m k d : ℕ}

theorem scalar_moment (hq : ∀ x ∈ s, 0 ≤ q x) {f : Ω → Direction}
    (he : ∀ j ∈ range (m+1), ∑ x ∈ s, q x * |coeff j (f x)|^d ≤ K) :
    ∑ x ∈ s, q x * testNorm m 1 (f x)^d ≤ (m+1:ℝ)^(d+1)*K := by
  simpa only [testNorm, radius_eq, realNorm_eq, abs_one, one_pow, mul_one, card_range,
    Nat.cast_add, Nat.cast_one] using sum_moment hq nonempty_range_add_one
      (fun x j => |coeff j (f x)|) (fun _ _ _ _ => abs_nonneg _) he

theorem plane_moment (hq : ∀ x ∈ s, 0 ≤ q x) (ha : 0 < a) {f : Ω → Form}
    (hf : ∀ x ∈ s, Graded (f x))
    (he : ∀ i ∈ range (m+1), ∀ j ∈ range (m+1), ∑ x ∈ s,
      q x * |coeff j (sample (i:ℝ) (f x))|^d ≤ K) (k : ℕ) :
    ∑ x ∈ s, q x * radius (testNorm k a) m a⁻¹ (pack a (f x))^d ≤
      interpolationCost m k ^ d * ((m+1:ℝ)^(d+1)*((m+1:ℝ)^(d+1)*K)) := by
  have hc := zero_le_one.trans (interpolationCost_one m k)
  have hm := sum_moment hq nonempty_range_add_one
    (fun x i => testNorm m 1 (sample (i:ℝ) (f x)))
    (fun _ _ _ _ => apply_nonneg _ _) (fun i hi => scalar_moment hq (he i hi))
  rw [card_range, Nat.cast_add, Nat.cast_one] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (pow_nonneg hc _))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _)
    ((hf x hx).radius ha m k) d) (hq x hx)

theorem panel_moment (hq : ∀ x ∈ s, 0 ≤ q x) {Z : Ω → Fin 3 → ℝ} {W : Ω → ℝ}
    (hz : ∀ x ∈ s, ∀ j, 0 ≤ Z x j) (hw : ∀ x ∈ s, 0 ≤ W x)
    (hs : ∀ x ∈ s, W x ≤ 16 * ∑ j : Fin 3, Z x j)
    (he : ∀ j, ∑ x ∈ s, q x * Z x j ^ d ≤ K) :
    ∑ x ∈ s, q x * W x ^ d ≤ 16^d * (3^(d+1) * K) := by
  have h := sum_moment hq univ_nonempty Z (fun x hx j _ => hz x hx j) (fun j _ => he j)
  rw [card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw x hx) (hs x hx) _) (hq x hx)

def original (t : Change) (x : t.Ω) : Option t.I → Fin 3 → Shift
  | none, 0 => 1
  | none, 1 => t.Q x
  | none, 2 => 0
  | some i, 0 => (t.pair x i).d
  | some i, 1 => (t.pair x i).u
  | some i, 2 => (t.pair x i).f

def shifted (t : Change) (x : t.Ω) : Option t.I → Fin 3 → Direction
  | none, 0 => 1
  | none, 1 => t.P x
  | none, 2 => 0
  | some _, 0 => 0
  | some i, 1 => (t.pair x i).U
  | some i, 2 => (t.pair x i).F

abbrev Panel (t : Change) := t.Ω → Option t.I → Fin 3 → Form

structure Fits (t : Change) (a : ℝ) (f : Panel t) : Prop where
  graded : ∀ x ∈ t.atoms, ∀ i j, Graded (f x i j)
  scaled : ∀ x ∈ t.atoms, ∀ i j, original t x i j = pack a (f x i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
