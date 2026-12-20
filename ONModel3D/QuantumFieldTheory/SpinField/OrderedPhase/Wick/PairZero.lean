module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.SplitMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Separated
import Mathlib.Tactic.FinCases

/-! A separated partner contributes zero to the inserted pairing sum.
Only the two test supports need to be disjoint. The spin directions
can coincide and the remaining slots are unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Critical (RealTest)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

theorem Realized.splitMoment_zero (h : Realized μ) (a : Fin n → SpinSpace N)
    {i j : Fin n} (hij : i ≠ j) (f : Fin n → RealTest)
    (hf : ∀ k, HasCompactSupport (⇑(f k)))
    (hd : Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j)))) :
    h.data.splitMoment {i,j} (readings a (laplaceTests i f)) = 0 := by
  let e : Fin 2 → Fin n := ![i,j]
  have hp : Pairwise fun k l => Disjoint (tsupport (⇑(f (e k)))) (tsupport (⇑(f (e l)))) := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · exact (hkl rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hkl rfl).elim
  have hpair := h.insertion_pairwise (fun k => a (e k)) 0 (fun k => f (e k))
    (fun k => hf (e k)) hp
  rw [h.data.splitMoment_apply,blockMoment_pair μ _ hij]
  apply mul_eq_zero_of_left
  simp only [h.data.insertion_apply,h.data.moment_apply,mixedMoment,Fin.prod_univ_two,
    readings,laplaceTests_self,laplaceTests_other (one_ne_zero : (1 : Fin 2) ≠ 0)] at hpair
  simp only [readings,laplaceTests_self,laplaceTests_other hij.symm]
  exact hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
