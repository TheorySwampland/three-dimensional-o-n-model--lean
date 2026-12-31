module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Four

/-! A common test algebra receives the sum of information along a chain of nested regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
    {D E T A B P Q W U : VonNeumannAlgebra H}

theorem between (v : Vacuum x) (ht : Approximable T) (ha : Approximable A)
    (hd : D ≤ E) (he : Apart E W) (hp : Apart P A)
    (htw : T ≤ W) (haw : A ≤ W) (hl : join D T ≤ P) (hu : Q ≤ join E T) :
    chargeAt x P Q A ≤ chargeAt x D E W := by
  have hs : Apart T A := hp.mono ((le_join_right _ _).trans hl) le_rfl
  have h₁ := he.mono le_rfl htw
  have h₂ := he.mono le_rfl haw
  have h₃ := v.recovery.split v.unit v.finite (adjoins x) hd h₁ h₂ hs ht ha
  refine (chargeAt_le_of_interval v.unit hl hu hp (h₂.join_left hs)).trans ?_
  exact (le_add_left le_rfl).trans (h₃.symm.le.trans (chargeAt_mono _ _ _ (join_le.mpr ⟨htw,haw⟩)))

theorem buffer (v : Vacuum x) (ht : Approximable T) (ha : Approximable A)
    (hb : Approximable B) (hd : D ≤ E) (he : Apart E W) (hpu : P ≤ U)
    (hu : Apart U A) (hub : Apart U B) (hab : Apart A B)
    (htw : T ≤ W) (haw : A ≤ W) (hl : join D T ≤ U) (hh : join U B ≤ join E T)
    (hq : Q ≤ join U A) :
    chargeAt x P Q B ≤ chargeAt x P U B + chargeAt x D E W := by
  have hc := hub.join_left hab
  refine (chargeAt_le_of_interval v.unit le_rfl hq (hub.mono hpu le_rfl) hc).trans ?_
  rw [chain v hb hpu (le_join_left U A) hc,Strong.Opening.flip v ha hb hu.symm hab hub]
  exact add_le_add le_rfl (between v ht ha hd he hu htw haw hl hh)

theorem accumulate (v : Vacuum x) (hw : Approximable W)
    {R : ℕ → VonNeumannAlgebra H} {n : ℕ}
    (h : ∀ i j : ℕ, i ≤ j → j ≤ n → R i ≤ R j) (ha : Apart (R n) W) :
    ∑ i ∈ Finset.range n, chargeAt x (R i) (R (i+1)) W ≤ chargeAt x (R 0) (R n) W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h n _ (Nat.le_succ _) le_rfl
    rw [Finset.sum_range_succ,chain v hw (h _ n (Nat.zero_le _) (Nat.le_succ _)) hs ha]
    exact add_le_add (ih (fun i j hij hj => h i j hij (Nat.le_succ_of_le hj))
      (ha.mono hs le_rfl)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
