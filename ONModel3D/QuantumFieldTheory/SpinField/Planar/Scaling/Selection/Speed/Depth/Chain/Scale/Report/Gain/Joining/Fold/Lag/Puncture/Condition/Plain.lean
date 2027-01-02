module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
import Mathlib.Tactic.Ring

/-! Replace all gates of a fixed-length word on the same law. A mixed exterior is charged as two subproducts, one of original letters and one of predicted reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℕ} {R : ℝ}

theorem switch (Q : Model Ω) (M F : ι → Ω → Direction)
    (h : ∀ i, ∀ D E : Finset ι, i ∉ D → i ∉ E →
      let O := (∏ b ∈ D, M b) * (∏ b ∈ E, F b)
      testNorm k 1 (Q.law (O * F i) - Q.law (O * M i)) ≤ R) :
    testNorm k 1 (Q.law (∏ b, F b) - Q.law (∏ b, M b)) ≤ Fintype.card ι * R := by
  let U := fun D : Finset ι => Q.law ((∏ b ∈ D, M b) * ∏ b ∈ univ \ D, F b)
  have he (D : Finset ι) :
      testNorm k 1 (Q.law (∏ b, F b) - U D) ≤ D.card * R := by
    induction D using Finset.induction_on with
    | empty => simp [U]
    | @insert i D hi ih =>
      have hm : i ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ i,hi⟩
      let E := (univ \ D).erase i
      have hu : univ \ insert i D = E := by
        ext b
        simp only [E,mem_sdiff,mem_univ,mem_insert,mem_erase]
        tauto
      have hh := h i D E hi (by simp [E])
      let O := (∏ b ∈ D, M b) * ∏ b ∈ E, F b
      have ha : U D = Q.law (O * F i) := by
        unfold U O E
        rw [mul_assoc _ (∏ b ∈ (univ \ D).erase i, F b),prod_erase_mul _ _ hm]
      have hb : U (insert i D) = Q.law (O * M i) := by
        unfold U O
        rw [hu,prod_insert hi]
        exact congrArg Q.law (by ring)
      rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,
        ← sub_add_sub_cancel _ (U D)]
      refine (map_add_le_add ..).trans (add_le_add ih ?_)
      rw [ha,hb]
      exact hh
  simpa [U] using he univ

variable {A : Type} [Fintype A] [Nonempty A] {S : Finset Site}
    {Q : Model (↥S → A)} {Y : ι → Type} [∀ i, Fintype (Y i)]
    {T : ∀ i, Kernel (↥S → A) (Y i)} (M : ι → (↥S → A) → Direction)

theorem plain_all (W D : ι → Set Site)
    (ht : ∀ i, Test Q (T i) (W i) (D i) k R)
    (hm : ∀ i, Local (W i) (M i))
    (he : ∀ i, ∀ E : Finset ι, i ∉ E →
      Local (D i) (∏ b ∈ E, M b) ∧ Local (D i) (∏ b ∈ E, predicted Q T M b))
    (hp : ∀ E : Finset ι, Strong Q k R (∏ b ∈ E, M b) ∧
      Strong Q k R (∏ b ∈ E, predicted Q T M b)) :
    testNorm k 1 (Q.law (∏ b, predicted Q T M b) - Q.law (∏ b, M b)) ≤
      Fintype.card ι * R⁻¹ := by
  apply switch
  intro i E G h₁ h₂ O
  have hs : Strong Q k R (M i) := by simpa only [prod_singleton] using (hp {i}).1
  unfold predicted
  rw [plain,map_neg_eq_map]
  exact (ht i).apply (hm i) (functions_mul (he i E h₁).1 (he i G h₂).2)
    (hs.moderate (ht i).one) ((hp E).1.mul (hp G).2) (.inl rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
