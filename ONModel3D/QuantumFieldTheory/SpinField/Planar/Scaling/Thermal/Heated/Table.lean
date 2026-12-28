module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A local magnetic word and its fixed external dipole. Only the
inner word moves, so we retain the annular constraints and the outer
normalization unchanged throughout the short-distance recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Config Point)
open Reheat (profile)

/-- The bound on the inner ball is tracked separately during the
iteration. The cutoff applies to the individual assigned factors. -/
structure Table (N : ℕ) (s : ℝ) where
  n : ℕ
  size : n ≤ N
  x : Config 2 (2*n)
  d : Fin (2*n) → ℝ
  factors : Component.Distances x d
  cutoff : ∀ i, s ^ (-(N:ℝ)) ≤ d i
  left : Point 2
  right : Point 2
  first : radius left ∈ Icc (s/(N+1)) (s*(N+1))
  second : radius right ∈ Icc (s/(N+1)) (s*(N+1))
  gap : radius (left-right) ∈ Icc (s/(N+1)) (s*(N+1))

namespace Table

variable {N : ℕ} {s b κ t : ℝ} {P : FieldLaw 2}

def initial (a : Arrangement N s) : Table N s where
  n := a.pairs
  size := a.size
  x := Sign.tail a.x
  d := Sign.tail a.d
  factors := Sign.distances_tail a.factors
  cutoff i := a.cutoff i.succ.succ
  left := a.x 0
  right := a.x 1
  first := a.first
  second := a.second
  gap := a.gap

theorem initial_bound (a : Arrangement N s) (i : Fin (2*(initial a).n)) :
    ‖(initial a).x i‖ ≤ N+1 :=
  (Collision.norm_le_radius _).trans (a.localBall i)

def marked (a : Table N s) (P : FieldLaw 2) (y : Config 2 (2*a.n)) : ℝ :=
  Sign.product P (Sign.neutral a.n) (Fin.cons a.left (Fin.cons a.right y)) /
    profile P (radius (a.left-a.right))

def plain (a : Table N s) (P : FieldLaw 2) (y : Config 2 (2*a.n)) : ℝ :=
  Sign.cosine P (Sign.neutral a.n) y

def value (a : Table N s) (P : FieldLaw 2) (κ : ℝ) : ℝ :=
  weight a.d κ * (a.marked P a.x - a.plain P a.x)

theorem initial_value (a : Arrangement N s) (P : FieldLaw 2) (κ : ℝ) :
    (initial a).value P κ = a.response P κ := by
  have he : Fin.cons (a.x 0) (Fin.cons (a.x 1) (Sign.tail a.x)) = a.x := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cons_succ,Sign.tail]
  simp only [value,marked,plain,initial,he,weight,Arrangement.response]
  rfl

variable {a : Table N s} {A : Finset (Fin (2*a.n))} {i : Fin (2*a.n)}

/-- One prefix sample of the same magnetic arrangement. -/
def sample (h : Isolated a.x A s b) (hi : i ∈ A) (hs : 1 < s) (hb : 0 < b)
    (hu : 2 ≤ s ^ b) (ht : t ∈ Icc (s ^ (2*b)) (s ^ (3*b))) : Table N s where
  n := a.n
  size := a.size
  x := enlarge a.x A i t
  d := factor a.d A (s ^ (-(N:ℝ))) t
  factors := (distances h hi a.factors a.cutoff hs hb hu ht).1
  cutoff := (distances h hi a.factors a.cutoff hs hb hu ht).2
  left := a.left
  right := a.right
  first := a.first
  second := a.second
  gap := a.gap

theorem sample_value (h : Isolated a.x A s b) (hi : i ∈ A) (hs : 1 < s) (hb : 0 < b)
    (hu : 2 ≤ s ^ b) (ht : t ∈ Icc (s ^ (2*b)) (s ^ (3*b))) (hκ : 0 ≤ κ) :
    let y := enlarge a.x A i t
    |(t ^ (κ * A.card) * weight a.d κ) * (a.marked P y - a.plain P y)| ≤
      ((2:ℝ) ^ κ) ^ (2*N) * |(sample h hi hs hb hu ht).value P κ| := by
  have ht' := (Real.rpow_pos_of_pos (zero_lt_one.trans hs) (2*b)).trans_le ht.1
  have hn := Nat.mul_le_mul_left 2 a.size
  have hw := weight_bound a.factors hκ hn ht' A (s ^ (-(N:ℝ)))
  have hw₀ := weight_pos a.factors κ
  have hw₁ := weight_pos (sample h hi hs hb hu ht).factors κ
  dsimp only [value]
  rw [abs_mul,abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht' _) hw₀),abs_mul,abs_of_pos hw₁,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
