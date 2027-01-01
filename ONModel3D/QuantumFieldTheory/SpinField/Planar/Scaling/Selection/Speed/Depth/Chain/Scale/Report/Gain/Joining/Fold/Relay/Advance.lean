module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Propagate the predicted representative of an arbitrary input under the same wall and the same inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical
namespace System

variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ]
    {V : Finset Site} {k n j : ℕ} {r q δ γ ε η M M₀ K H B W ξ : ℝ}
    {S : System (↥V → A) κ} {T : Kernel (↥V → A) J} {P : Kernel (↥V → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction} {U Z : Set Site}
    {X : (↥V → A) → Direction}
    {L R : κ → Menu (↥V → A)}
    {G : κ → κ → ℝ}

variable (h : S.Measured j T P k r δ γ ε η K H Z U G L R)
    (ht : Mark.Tuning M₀ M H K δ γ ε) (he : 0 ≤ η)
    (a : S.Connected j T P k n r η B M₀ Z X D E f)
    (ha : Mark.allowance η H K 0 B n ≤ B^n)

include h ht he a ha

theorem gain_bound (i : κ) :
    testNorm k r (S.gain j i X) ≤ (Fintype.card κ:ℝ)*(5*(M+2))*B^n := by
  rw [gain_apply]
  refine (map_sum_le_sum ..).trans ?_
  rw [mul_assoc (Fintype.card κ:ℝ),← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun b _ => (map_mul_le_mul _ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (h.fixed i b).1 (closed_bound h ht he a ha b)
    (apply_nonneg ..) (by norm_num)

theorem advance (hb : 3+Fintype.card κ*W^2 ≤ B) (hm : M ≤ W)
    (hw : (Fintype.card κ:ℝ)*(5*(M+2)) ≤ W) :
    Prediction S.law k r U T (S.step j X)
      (Mark.output S.law T P k r δ γ (S.slots j) (S.wall j) (Cut.Program.word {X}) L f)
      (B^(n+1)) (η*((n+1:ℕ):ℝ)*B^(n+1)) := by
  rw [← S.erase]
  have hB := zero_le_one.trans a.rate
  exact Mark.predict h ht he a.paired hb hm fun i => by
    rw [S.contraction_eq]
    exact (gain_bound h ht he a ha i).trans
      (mul_le_mul_of_nonneg_right hw (pow_nonneg hB _))

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
