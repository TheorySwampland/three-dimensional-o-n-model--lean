module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Product
import Mathlib.Tactic.Ring

/-! Change only the selected points. At each step the remaining product consists solely of original or already substituted legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Finset PowerSeries TreeJet WordJet
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Condition (forecast)
open scoped Classical

variable {Ω I Y : Type} [Fintype Ω] [Fintype I] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {k n : ℕ} {B : ℝ} {F : Ω → Direction}

variable {ι : Type} [DecidableEq ι]

theorem telescope (Q : Model Ω) (O : Ω → Direction) (E : Finset ι)
    (M L : ι → Ω → Direction)
    (h : ∀ i ∈ E, ∀ F : ι → Ω → Direction, (∀ b, F b = M b ∨ F b = L b) →
      let V := O * ∏ b ∈ E.erase i, F b
      testNorm k 1 (Q.law (V * M i) - Q.law (V * L i)) ≤ B) :
    testNorm k 1 (Q.law (O * ∏ i ∈ E, M i) - Q.law (O * ∏ i ∈ E, L i)) ≤ E.card*B := by
  let G (D : Finset ι) (b : ι) := if b ∈ D then L b else M b
  let U (D : Finset ι) := Q.law (O * ∏ b ∈ E, G D b)
  have he (D : Finset ι) (hd : D ⊆ E) : testNorm k 1 (U ∅ - U D) ≤ D.card*B := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have hm : i ∈ E := hd (mem_insert_self ..)
      let V := O * ∏ b ∈ E.erase i, G D b
      have ha : U D = Q.law (V * M i) := by
        unfold U V
        rw [mul_assoc,show M i = G D i from (ite_eq_right hi).symm,
          prod_erase_mul _ _ hm]
      have hb : U (insert i D) = Q.law (V * L i) := by
        have hv : ∏ b ∈ E.erase i, G (insert i D) b = ∏ b ∈ E.erase i, G D b := by
          refine prod_congr rfl fun b hb => ?_
          simp [G,(mem_erase.mp hb).1]
        unfold U V
        rw [← prod_erase_mul E (G (insert i D)) hm,hv,← mul_assoc]
        simp only [G,mem_insert_self,ite_true]
      rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,
        ← sub_add_sub_cancel _ (U D)]
      refine (map_add_le_add ..).trans (add_le_add (ih ((subset_insert ..).trans hd)) ?_)
      rw [ha,hb]
      exact h i hm (G D) fun b => by by_cases h : b ∈ D <;> simp [G,h]
  have ht : (∏ b ∈ E, G E b) = ∏ b ∈ E, L b :=
    prod_congr rfl fun b hb => ite_eq_left hb
  specialize he E (Subset.refl _)
  unfold U at he
  rw [ht] at he
  simpa only [G,notMem_empty,ite_false] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
