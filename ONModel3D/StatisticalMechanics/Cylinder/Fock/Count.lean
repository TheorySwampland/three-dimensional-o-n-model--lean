module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Power
import Mathlib.Tactic

/-! A weak composition of one occupation number records how many slots carry each transverse index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {I : Type} [Fintype I] {n : ℕ}

structure Count (I : Type) [Fintype I] (n : ℕ) where
  qty : I → ℕ
  total : ∑ i, qty i = n

theorem Count.ext {p q : Count I n} (h : ∀ i, p.qty i = q.qty i) : p = q := by
  cases p
  cases q
  rw [Count.mk.injEq]
  exact funext h

def flatten (I : Type) [Fintype I] : (Σ n, Count I n) ≃ (I → ℕ) where
  toFun c := c.2.qty
  invFun f := ⟨∑ i, f i, f, rfl⟩
  left_inv := by
    rintro ⟨n, f, rfl⟩
    rfl
  right_inv _ := rfl

variable [DecidableEq I]

def tally (i : Fin n → I) : Count I n where
  qty r := Fintype.card {t // i t = r}
  total := by
    simpa [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv i)

theorem tally_eq (i : Fin n → I) (r : I) :
    (tally i).qty r = ∑ t, if i t = r then 1 else 0 := by
  simp only [tally, Fintype.card_subtype, sum_boole, Nat.cast_id]

/-- Assign disjoint blocks of slots of the specified sizes. -/
theorem tally_surjective (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Function.Surjective (tally (I := I) (n := n)) := by
  intro c
  let e : Fin n ≃ Σ i, Fin (c.qty i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [c.total])).symm
  refine ⟨fun t => (e t).1, Count.ext fun r => ?_⟩
  rw [tally_eq, Equiv.sum_comp e (fun x => if x.1 = r then (1 : ℕ) else 0),
    Fintype.sum_sigma, sum_eq_single_of_mem r (mem_univ _)]
  · simp
  · intro k _ hk
    simp [hk]

@[instance_reducible, instance] def countFintype (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Fintype (Count I n) := by
  classical
  exact Fintype.ofSurjective _ (tally_surjective I n)

theorem tally_weight (z : I → ℂ) (i : Fin n → I) :
    (∏ t, z (i t)) = ∏ r, z r ^ (tally i).qty r := by
  rw [← Fintype.prod_fiberwise' i z]
  simp only [prod_const, card_univ, tally]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
