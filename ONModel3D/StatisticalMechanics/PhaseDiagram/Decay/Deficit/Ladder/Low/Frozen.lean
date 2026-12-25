module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Phase

/-! The second and the third cumulants along one path, frozen at times of their slots: the
drift is minus a square of the matrix of the first replies, and a contraction of the first with
the second replies. slow/triangle.md (2), (3), positive/single.md, the section on the second and
the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}

/-- The second and third cumulants along a path up to the time `τ`, with the replies to the
reports and the strengths `θ`. -/
structure Flow (V : Type) (K : ℕ) where
  two : ℕ → V → V → ℝ
  three : ℕ → V → V → V → ℝ
  first : Fin K → V → ℝ
  second : Fin K → V → V → ℝ
  third : Fin K → V → V → V → ℝ
  θ : Fin K → ℝ
  τ : ℕ
  τ_le : τ ≤ K
  two_succ : ∀ k : Fin K, k.val < τ → ∀ x y, two (k.val+1) x y = two k.val x y +
    (θ k * second k x y - θ k^2 * (first k x * first k y))
  three_succ : ∀ k : Fin K, k.val < τ → ∀ x y z, three (k.val+1) x y z = three k.val x y z +
    (θ k * third k x y z - θ k^2 * (first k x * second k y z + first k y * second k x z +
      first k z * second k x y) + 2 * θ k^3 * (first k x * first k y * first k z))

namespace Flow

variable (F : Flow V K) (s : V → ℕ)

/-- The step `k` is before `τ` and the end of the slot `x`. -/
def on (k : Fin K) (x : V) : ℝ := if k.val < s x ∧ k.val < F.τ then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The value at a stopped time as a sum of increments. -/
theorem telescope {a : ℕ → ℝ} {d : Fin K → ℝ} (h : ∀ k : Fin K, k.val < F.τ → a (k.val+1) = a k.val + d k)
    (t : ℕ) : a (min t F.τ) = a 0 + ∑ k, if k.val < t ∧ k.val < F.τ then d k else 0 := by
  have h1 (n : ℕ) (hn : n ≤ F.τ) : a n = a 0 + ∑ k, if k.val < n then d k else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < K := (Nat.lt_of_succ_le hn).trans_le F.τ_le
      rw [h ⟨n,hn'⟩ hn, ih (Nat.le_of_succ_le hn), add_assoc]
      congr 1
      have h2 (k : Fin K) : (if k.val < n+1 then d k else 0) =
          (if k.val < n then d k else 0) + if k = ⟨n,hn'⟩ then d k else 0 := by
        by_cases h3 : k = ⟨n,hn'⟩
        · subst h3; simp
        · have h4 : k.val ≠ n := fun h4 => h3 (Fin.ext h4)
          have h5 : k.val < n+1 ↔ k.val < n := by omega
          simp only [h5, h3, ite_false, add_zero]
      simp only [h2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [h1 _ (min_le_right _ _)]
  simp only [lt_min_iff]

/-- The second cumulants frozen at the ends of the slots. -/
def frozenTwo : Matrix V V ℝ := Matrix.of fun x y => F.two (min (min (s x) (s y)) F.τ) x y

/-- The third cumulants frozen at the ends of the slots, one slot against the others. -/
def frozenThree : Matrix V (V × V) ℝ :=
  Matrix.of fun x p => F.three (min (min (s x) (min (s p.1) (s p.2))) F.τ) x p.1 p.2

/-- The rows of the first replies. -/
def rowOne : Matrix (Fin K) V ℝ := Matrix.of fun k x => F.on s k x * (F.θ k * F.first k x)

/-- The rows of the second replies. -/
def rowTwo : Matrix (Fin K) (V × V) ℝ :=
  Matrix.of fun k p => F.on s k p.1 * F.on s k p.2 * (F.θ k * F.second k p.1 p.2)

/-- The martingale part of the second cumulants. -/
def noiseTwo : Matrix V V ℝ :=
  Matrix.of fun x y => ∑ k, F.on s k x * F.on s k y * (F.θ k * F.second k x y)

/-- The martingale part of the third cumulants. -/
def noiseThree : Matrix V (V × V) ℝ := Matrix.of fun x p =>
  ∑ k, F.on s k x * (F.on s k p.1 * F.on s k p.2) * (F.θ k * F.third k x p.1 p.2)

/-- The cubic part of the third cumulants. -/
def cube : Matrix V (V × V) ℝ := Matrix.of fun x p =>
  ∑ k, F.rowOne s k x * (F.rowOne s k p.1 * F.rowOne s k p.2)

omit [Fintype V] [DecidableEq V] in
theorem on_mul (k : Fin K) (x y : V) : F.on s k x * F.on s k y =
    if k.val < min (s x) (s y) ∧ k.val < F.τ then 1 else 0 := by
  simp only [on, lt_min_iff]
  by_cases h1 : k.val < s x <;> by_cases h2 : k.val < s y <;> by_cases h3 : k.val < F.τ <;>
    simp [h1, h2, h3]

omit [Fintype V] [DecidableEq V] in
theorem on_sq (k : Fin K) (x : V) : F.on s k x * F.on s k x = F.on s k x := by
  simp only [on]; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The frozen second cumulants: the start, the martingale, and minus a square. -/
theorem frozenTwo_eq : F.frozenTwo s = Matrix.of (F.two 0) + F.noiseTwo s -
    (F.rowOne s)ᵀ * F.rowOne s := by
  refine Matrix.ext fun x y => ?_
  have h1 := F.telescope (a := fun k => F.two k x y) (fun k hk => F.two_succ k hk x y)
    (min (s x) (s y))
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  simp only [frozenTwo, noiseTwo, rowOne, of_apply, transpose_apply]
  rw [h1, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h2 := F.on_mul s k x y
  have h3 : (if k.val < min (s x) (s y) ∧ k.val < F.τ then F.θ k * F.second k x y -
      F.θ k^2 * (F.first k x * F.first k y) else 0) = F.on s k x * F.on s k y *
        (F.θ k * F.second k x y - F.θ k^2 * (F.first k x * F.first k y)) := by
    rw [h2]; split_ifs <;> simp
  rw [h3]
  ring

omit [Fintype V] [DecidableEq V] in
/-- The frozen third cumulants. The contractions put one slot on the first reply. -/
theorem frozenThree_apply (x y z : V) : F.frozenThree s x (y,z) = F.three 0 x y z +
    F.noiseThree s x (y,z) - (((F.rowOne s)ᵀ * F.rowTwo s) x (y,z) +
      ((F.rowOne s)ᵀ * F.rowTwo s) y (x,z) + ((F.rowOne s)ᵀ * F.rowTwo s) z (x,y)) +
        2 * F.cube s x (y,z) := by
  have h1 := F.telescope (a := fun k => F.three k x y z) (fun k hk => F.three_succ k hk x y z)
    (min (s x) (min (s y) (s z)))
  simp only [Matrix.mul_apply, frozenThree, noiseThree, rowOne, rowTwo, cube, of_apply,
    transpose_apply]
  rw [h1, mul_sum]
  simp only [← sum_add_distrib, add_sub_assoc, ← sum_sub_distrib, add_assoc]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h2 : F.on s k x * (F.on s k y * F.on s k z) =
      if k.val < min (s x) (min (s y) (s z)) ∧ k.val < F.τ then 1 else 0 := by
    simp only [on, lt_min_iff]
    by_cases h1 : k.val < s x <;> by_cases h2 : k.val < s y <;> by_cases h3 : k.val < s z <;>
      by_cases h4 : k.val < F.τ <;> simp [h1, h2, h3, h4]
  have h3 (d : ℝ) : (if k.val < min (s x) (min (s y) (s z)) ∧ k.val < F.τ then d else 0) =
      F.on s k x * (F.on s k y * F.on s k z) * d := by rw [h2]; split_ifs <;> simp
  rw [h3]
  ring

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
