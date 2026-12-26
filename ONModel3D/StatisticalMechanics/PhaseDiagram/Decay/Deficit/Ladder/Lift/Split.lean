module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Insert
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-! The coefficient of the insertion is exactly the ratio of the two shape and factorial
weights. The endpoint weights multiply over the new and old groups, also when restricted
to the live slots. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Finset Matrix Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick)

variable {V : Type} [DecidableEq V] {K d k r : ℕ}

/-- The same weights on the finer family, ignoring the endpoints in the shape. -/
def fine (K : ℕ) (Λ : Scale V) : Scale (Slot V K) where
  A := Λ.A
  L := Λ.L
  T := Λ.T
  v := Λ.v
  height z := Λ.height z.1
  A_nonneg := Λ.A_nonneg
  one_le := Λ.one_le
  v_pos := Λ.v_pos
  height_le z := Λ.height_le z.1

omit [DecidableEq V] in
theorem scale_sq (Λ : Scale V) (x : Fin r → V) :
    scale Λ x ^ 2 = Λ.weight x / (r.factorial * Λ.v ^ (2*r)) :=
  Real.sq_sqrt (square_nonneg Λ.v_pos _)

omit [DecidableEq V] in
theorem scale_split (Λ : Scale V) (x : Fin (d+k) → V) (S : Pick d k) :
    scale Λ x = Λ.coef x S * scale Λ (S.split x).2 := by
  have hn {r : ℕ} (z : Fin r → V) : 0 ≤ scale Λ z := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (hn _) (mul_nonneg (Λ.coef_nonneg _ _) (hn _))).mp ?_
  have h1 : 0 < Λ.weight (S.split x).2 := Shape.weight_pos
  have h2 : 0 < Λ.weight x := Shape.weight_pos
  have hv := Λ.v_pos
  rw [mul_pow, scale_sq, scale_sq, Scale.coef, Scale.norming, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.mul_add, pow_add,
    mul_comm 2 d, pow_mul Λ.v d 2]
  field_simp

omit [DecidableEq V] in
theorem fine_split (Λ : Scale V) (z : Fin (d+k) → Slot V K) (S : Pick d k) :
    scale Λ (sites z) = (fine K Λ).coef z S * scale Λ (sites (S.split z).2) :=
  scale_split Λ (sites z) S

theorem fraction_split (site : Fin K → V) (m : ℕ) (z : Fin (d+k) → Slot V K) (S : Pick d k) :
    fraction site m z = fraction site m (S.split z).1 * fraction site m (S.split z).2 := by
  rw [fraction, ← Equiv.prod_comp S.equiv, Fintype.prod_sum_type]
  rfl

omit [DecidableEq V] in
theorem stop_open (j : Fin K) (z : Fin r → Slot V K) :
    j.val < stop z ↔ ∀ i, j.val < (z i).2.val := le_first j.isLt

omit [DecidableEq V] in
theorem stop_split (j : Fin K) (z : Fin (d+k) → Slot V K) (S : Pick d k) :
    j.val < stop z ↔ j.val < stop (S.split z).1 ∧ j.val < stop (S.split z).2 := by
  simp only [stop_open]
  refine ⟨fun h => ⟨fun i => h (S.equiv (.inl i)),fun i => h (S.equiv (.inr i))⟩,fun h i => ?_⟩
  obtain ⟨x | x,rfl⟩ := S.equiv.surjective i
  · exact h.1 x
  · exact h.2 x

theorem liveWeight_split (site : Fin K → V) (m : ℕ) (j : Fin K) (z : Fin (d+k) → Slot V K)
    (S : Pick d k) :
    liveWeight site m j z = liveWeight site m j (S.split z).1 * liveWeight site m j (S.split z).2 := by
  simp only [liveWeight, stop_split j z S, fraction_split site m z S]
  by_cases h : j.val < stop (S.split z).1 <;> by_cases h' : j.val < stop (S.split z).2 <;> simp [h,h']

/-- A permutation of slots preserves the endpoint weights. -/
theorem liveWeight_perm (site : Fin K → V) (m : ℕ) (j : Fin K) (z : Fin r → Slot V K)
    (π : Equiv.Perm (Fin r)) : liveWeight site m j (z ∘ π) = liveWeight site m j z := by
  have h : j.val < stop (z ∘ π) ↔ j.val < stop z := by
    simp only [stop_open, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  have h1 : fraction site m (z ∘ π) = fraction site m z := Equiv.prod_comp π
    (fun i => √(own site m (z i).1 (z i).2))
  simp only [liveWeight, h, h1]

omit [DecidableEq V] in
theorem scale_perm (Λ : Scale V) (x : Fin r → V) (π : Equiv.Perm (Fin r)) :
    scale Λ (x ∘ π) = scale Λ x := by
  have h := Shape.weight_equiv (A := Λ.A) (T := Λ.T) (L := Λ.L) π (Λ.height ∘ x)
  simp only [scale, square, ← Function.comp_assoc, h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
