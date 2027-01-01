module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weighted

/-! Place the averaged base coefficient and the finitely many signed coefficients under the same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Update.Dual (Priced)
open Reverse (lift normAt)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {M k r a : ℕ} {B D c ρ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem real_value (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (g : Test A s) (n : ℕ) :
    coeff n (weighted R F (fun z => C (g z))) = fullRow R F n g := by
  cases n with
  | zero =>
    rw [weighted_zero,fullRow]
    simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
  | succ n => exact weighted_real R F g n

theorem output_cost (hq : ∀ S x, 0 < entries q S x) (hr : 0 < r)
    (hB : 1 ≤ B) {F : ℕ → Reverse.Row A s}
    (h : ∀ j < k, Reverse.Cost q r a B (F j)) (d : ℕ) (hd : d ≤ k) :
    Update.Dual.Priced q r a B (fullRow (Update.average hq s) F d) := by
  cases d with
  | zero =>
    intro N hn f
    have he := Update.Power.average_priced hq s hr N hn f
    simp only [pow_zero,mul_one,one_mul] at he
    exact he.trans (le_mul_of_one_le_left (Reverse.normAt_nonneg _ _ _)
      (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (le_add_of_nonneg_right
        (Nat.cast_nonneg N)))))
  | succ d => exact (h d hd).bound

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
