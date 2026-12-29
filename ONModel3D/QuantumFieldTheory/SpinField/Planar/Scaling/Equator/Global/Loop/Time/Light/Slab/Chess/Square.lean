module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Ribbon

/-! # A signed local test reduced to four reflected copies -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


variable {S : Type*} {k l : ℕ}

def origin (m n : ℕ) (f : Box S k l → ℂ) : Mark S k l m n :=
  single m (Chain.single n f)

def rotate (f : Box S k l → ℂ) (x : Box S l k) : ℂ :=
  f (fun i j => x j i)

def bar (r : ℕ) [NeZero r] (f : Box S k l → ℂ) (a : ZMod (2*r)) (x : Box S l k) : ℂ :=
  if a.val % 2 = 0 then star (f (fun i j => x j i.rev)) else f (fun i j => x j i)

/-- One unreflected and three reflected copies of the same mark. -/
def square (f : Box S k l → ℂ) : Mark S k l 2 2 :=
  tile 1 (bar 1 (rotate f))

theorem read_origin (m n : ℕ) [NeZero m] [NeZero n] (f : Box S k l → ℂ)
    (x : Field S (m*(k+1)) (n*(l+1))) :
    read (origin m n f) x = f (view x 0 0) := by
  unfold read
  rw [Finset.prod_eq_single 0]
  · rw [Finset.prod_eq_single 0]
    · simp [origin,single,Chain.single]
    · intro a _ ha
      simp [origin,single,Chain.single,ha]
    · simp
  · intro a _ ha
    simp [origin,single,ha]
  · simp

theorem markFlip_one (m n : ℕ) :
    markFlip (1 : Mark S k l m n) = 1 := rfl

theorem markFlip_tile (r n : ℕ) [NeZero r] (f : Box S k l → ℂ) :
    markFlip (tile r (Chain.single n f)) = single n (bar r f) := by
  funext a b x
  by_cases ha : a = 0
  · simp [markFlip,tile,Chain.single,single,bar,ha,Function.comp_def]
  · simp [markFlip,tile,Chain.single,single,ha]

theorem markFlip_bar (r s : ℕ) [NeZero r] [NeZero s] (f : Box S k l → ℂ) :
    markFlip (tile s (bar r f)) = tile r (bar s (rotate f)) := by
  funext a b x
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;>
    simp [markFlip,tile,rotate,bar,ha,hb]

namespace Model

variable [Fintype S] [DecidableEq S] (D : Model S)

theorem reduce_square (r : ℕ) [NeZero r] (f : Box S k l → ℂ) :
    ‖D.total (tile r (bar r f))‖ ≤ ‖D.total (square f)‖ ^ (r*r) := by
  refine (D.shrink r (bar r f)).trans ?_
  rw [← D.total_flip (tile 1 _),markFlip_bar,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.shrink r _) _

theorem mark_bound (j : ℕ) (f : Box S k l → ℂ) :
    let r := 2^j
    let m := 2*r
    ‖D.total (origin m m f)‖^(m*m) ≤
      ‖D.total (square f)‖^(r*r) * ‖D.total (1 : Mark S k l m m)‖^(m*m-1) := by
  let r := 2^j
  let m := 2*r
  have hr : 0 < r := pow_pos (by decide) _
  have hm : 0 < m := Nat.mul_pos (by decide) hr
  let Z := ‖D.total (1 : Mark S k l m m)‖
  let B := ‖D.total (tile r (bar r f))‖
  have h₁ : ‖D.total (origin m m f)‖^m ≤
      ‖D.total (single m (bar r f))‖ * Z^(m-1) := by
    rw [← markFlip_tile, D.total_flip]
    exact D.distribute j (Chain.single m f)
  have h₂ : ‖D.total (single m (bar r f))‖^m ≤ B * Z^(m-1) := by
    unfold Z
    rw [← D.total_flip (1 : Mark S k l m m),markFlip_one]
    exact D.distribute j (bar r f)
  have hz : 0 ≤ Z := norm_nonneg _
  have he : m-1+(m-1)*m = m*m-1 := by
    rw [Nat.sub_mul,one_mul]
    have hge := Nat.mul_le_mul_left m hm
    rw [Nat.mul_one] at hge
    omega
  change ‖D.total (origin m m f)‖^(m*m) ≤ ‖D.total (square f)‖^(r*r) * Z^(m*m-1)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h₁ m).trans ?_
  rw [mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hz _)).trans ?_
  rw [mul_assoc, ← pow_add, he]
  exact mul_le_mul_of_nonneg_right (D.reduce_square r f) (pow_nonneg hz _)

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
