module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Frequency
import Mathlib.Tactic

/-! Pairing nonzero lattice momenta into real Fourier labels, with the first nonzero entry positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

def positive (k : Mode) : Prop := 0 < k.val 0 ∨ k.val 0 = 0 ∧ 0 < k.val 1

theorem positive_opposite (k : Mode) : positive (opposite k) ↔ ¬positive k := by
  have h : k.val 0 ≠ 0 ∨ k.val 1 ≠ 0 := by
    by_contra! he
    exact k.property (funext fun i => by fin_cases i <;> simp [he])
  simp only [positive, opposite_val, Pi.neg_apply]
  omega

abbrev Label := {k : Mode // positive k}

def signed {J : Type} (f : J → Mode) (p : J × Bool) : Mode :=
  if p.2 then f p.1 else opposite (f p.1)

theorem labels : Function.Bijective (signed (fun k : Label => k.val)) := by
  constructor
  · rintro ⟨k,b⟩ ⟨l,c⟩ h
    cases b <;> cases c <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] at h
    · have e : k.val = l.val := by
        simpa only [opposite_opposite] using congrArg opposite h
      rw [show k = l from Subtype.ext e]
    · exact ((positive_opposite k.val).mp (h.symm ▸ l.property) k.property).elim
    · exact ((positive_opposite l.val).mp (h ▸ k.property) l.property).elim
    · rw [show k = l from Subtype.ext h]
  · intro k
    by_cases h : positive k
    · exact ⟨(⟨k,h⟩, true), rfl⟩
    · exact ⟨(⟨opposite k, (positive_opposite k).mpr h⟩, false), opposite_opposite k⟩

theorem paired_product {J K : Type} [CommMonoid K] [TopologicalSpace K] [ContinuousMul K]
    [RegularSpace K] {a : K} {f : Mode → K} (hf : HasProd f a) {j : J → Mode}
    (hj : Function.Bijective (signed j)) :
    HasProd (fun i => f (j i) * f (opposite (j i))) a := by
  let e := Equiv.ofBijective _ hj
  refine (e.hasProd_iff.mpr hf).prod_fiberwise fun i => ?_
  have h := hasProd_fintype (fun b : Bool => f (e (i, b)))
  rw [Fintype.prod_bool] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
