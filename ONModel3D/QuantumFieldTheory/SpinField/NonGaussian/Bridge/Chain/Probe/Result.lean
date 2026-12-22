module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Expansion

/-! The finite mixed moment is one exact integral against all the original labelled paths. A separate one-chain formula starts in any residual graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

theorem start (g : Graph I E) (Y : J → I) (S : Finset J) (Q : I → ℝ) :
    terminal g Y S Q Q = harmonic g Y S Q := expand_start Y S Q (Sector.residual g Q) 0 0

theorem terminal_observe (g : Graph I E) (Y : J → I) (S : Finset J) (Q : I → ℝ)
    (hq : 0 ≤ q) :
    observe (table g Q (S.toList.map Y)) q =
      Z g q * ENNReal.ofReal (terminal g Y S Q q) := by
  rw [terminal_eq g Y S Q hq,Z,← ENNReal.ofReal_mul (vacuum_pos ..).le,
    mul_div_cancel₀ _ (vacuum_pos ..).ne']
  rfl

theorem mixed_observe (g : Graph I E) (w : I → ℝ) (k : ℕ) (Y : J → I) (S : Finset J)
    (hq : 0 ≤ q) :
    observe ((tap w)^[2*k] (table g q (S.toList.map Y))) q =
      ENNReal.ofReal (pairing k) * (Z g q * ENNReal.ofReal (mixed g w k Y S q)) := by
  rw [mixed_eq g w k Y S hq,Z,← ENNReal.ofReal_mul (vacuum_pos ..).le,
    ← ENNReal.ofReal_mul (pairing_pos _).le,← mul_div_assoc,mul_div_cancel₀ _ (vacuum_pos ..).ne',
    mul_div_cancel₀ _ (pairing_pos k).ne']
  rfl

theorem paths (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (Y : J → I) (S : Finset J) :
    iterate (mix g w w) k (observe (table g 1 (S.toList.map Y))) 1 =
      Z g 1 * ENNReal.ofReal (mixed g w k Y S 1) := by
  have he := even (equation g 1 (S.toList.map Y)) (positive _ _ _) hw zero_le_one le_rfl k
  rw [mixed_observe g w k Y S zero_le_one] at he
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (pairing_pos k)).ne'
    ENNReal.ofReal_ne_top).mp he.symm

theorem remaining (g : Graph I E) (hw : 0 ≤ w) (Y : J → I) (S : Finset J) (hq : 0 ≤ q) :
    act (mix g w w) (observe (table g q (S.toList.map Y))) q =
      Z g q * ENNReal.ofReal (mixed g w 1 Y S q) := by
  have he := step (equation g q (S.toList.map Y)) (positive _ _ _) hw hq le_rfl 0
  have hv := mixed_observe g w 1 Y S hq
  norm_num [pairing,Nat.factorial] at he hv
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp (he.symm.trans hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
