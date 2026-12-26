module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Stack
import Mathlib.Tactic

/-! The same mixer acts independently at every site. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real
open scoped Kronecker

variable {κ ι : Type*}

/-- All replica values at a given site. -/
def across (x : κ × ι → ℝ) (i : ι) : κ → ℝ := fun b => x (b, i)

/-- Apply a replica matrix separately at each site. -/
def broadcast (ι : Type*) [DecidableEq ι] (L : Matrix κ κ ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  L ⊗ₖ (1 : Matrix ι ι ℝ)

variable [Fintype κ] {L : Matrix κ κ ℝ} {q H : ℝ}

theorem Dissipative.abs_apply_le (hL : Dissipative L q) (hq : 1 ≤ q)
    {x : κ → ℝ} (hx : ∀ i, |x i| ≤ H) (i : κ) :
    |(L *ᵥ x) i| ≤ √(Fintype.card κ : ℝ) * H := by
  have hH := (abs_nonneg _).trans (hx i)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ j, (L *ᵥ x) j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((L *ᵥ x) j)) (Finset.mem_univ i)
    _ ≤ ∑ j, x j ^ 2 := by simpa [dotProduct, sq] using hL.contract hq x
    _ ≤ ∑ _j : κ, H ^ 2 := Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr ((hx j).trans (le_abs_self _))
    _ = _ := by simp

variable [Fintype ι]

theorem dot_across (x y : κ × ι → ℝ) : x ⬝ᵥ y = ∑ i, (across x i) ⬝ᵥ (across y i) := by
  rw [dot_replica]
  unfold dotProduct
  rw [Finset.sum_comm]
  rfl

theorem dot_eq_sum_sq (x : κ × ι → ℝ) : x ⬝ᵥ x = ∑ b, ∑ i, x (b, i) ^ 2 := by
  simp [dotProduct, Fintype.sum_prod_type, sq]

variable [DecidableEq ι]

theorem broadcast_mulVec (L : Matrix κ κ ℝ) (x : κ × ι → ℝ) (b : κ) (i : ι) :
    (broadcast ι L *ᵥ x) (b, i) = (L *ᵥ across x i) b := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, broadcast,
    Matrix.one_apply, across]

theorem across_broadcast (L : Matrix κ κ ℝ) (x : κ × ι → ℝ) (i : ι) :
    across (broadcast ι L *ᵥ x) i = L *ᵥ across x i := funext fun b => broadcast_mulVec L x b i

theorem Dissipative.broadcast (hL : Dissipative L q) : Dissipative (broadcast ι L) q := by
  intro x
  rw [dot_across, dot_across, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [across_broadcast]
  exact hL _

theorem Dissipative.abs_broadcast_apply_le (hL : Dissipative L q) (hq : 1 ≤ q)
    {x : κ × ι → ℝ} (hx : ∀ b i, |x (b, i)| ≤ H) (b : κ) (i : ι) :
    |(Linear.broadcast ι L *ᵥ x) (b, i)| ≤ √(Fintype.card κ : ℝ) * H := by
  rw [broadcast_mulVec]
  exact hL.abs_apply_le hq (fun j => hx j i) b

theorem Dissipative.sum_sq_broadcast_le (hL : Dissipative L q) (hq : 1 ≤ q)
    (x : κ × ι → ℝ) :
    (∑ b, ∑ i, (Linear.broadcast ι L *ᵥ x) (b, i) ^ 2) ≤ ∑ b, ∑ i, x (b, i) ^ 2 := by
  rw [← dot_eq_sum_sq, ← dot_eq_sum_sq]
  exact hL.broadcast.contract hq x

theorem broadcast_const (hL : ∀ c : ℝ, L *ᵥ (fun _ => c) = 0) (z : ι → ℝ) :
    broadcast ι L *ᵥ (fun p => z p.2) = 0 := by
  ext ⟨b, i⟩
  rw [broadcast_mulVec]
  exact congrFun (hL (z i)) b

/-- For an increment only squared deviations from the distinguished replica are charged. -/
theorem Dissipative.sum_sq_broadcast_sub_le (hL : Dissipative L q) (hq : 1 ≤ q)
    (hc : ∀ c : ℝ, L *ᵥ (fun _ => c) = 0) (x : κ × ι → ℝ) (z : ι → ℝ) :
    (∑ b, ∑ i, (Linear.broadcast ι L *ᵥ x) (b, i) ^ 2) ≤
      ∑ b, ∑ i, (x (b, i) - z i) ^ 2 := by
  have h := hL.sum_sq_broadcast_le hq (x - fun p => z p.2)
  rw [Matrix.mulVec_sub, broadcast_const hc z, sub_zero] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
