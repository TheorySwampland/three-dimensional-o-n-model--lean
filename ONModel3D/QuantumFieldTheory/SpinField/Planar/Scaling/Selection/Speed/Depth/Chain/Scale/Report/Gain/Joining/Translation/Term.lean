module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Cauchy
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each early term uses the same terminal multilinear pairing in both finite trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (exp)

/-- Frozen supports and derivative orders may change the spaces and the pairing.
Only the input vectors change between the two finite volumes. -/
inductive Term (m d : ℕ) (B c : ℝ) : ℝ → ℝ → Prop
  | matched {n : ℕ} {E : Fin n → Type} [∀ i, NormedAddCommGroup (E i)]
      [∀ i, NormedSpace ℝ (E i)] (f : ContinuousMultilinearMap ℝ E ℝ)
      (x z : ∀ i, E i) (hn : n ≤ d) (hf : ‖f‖ ≤ B * (m+1:ℝ)^d)
      (hx : ‖x‖ ≤ B) (hz : ‖z‖ ≤ B) (he : ‖x-z‖ ≤ B * exp (-c*m)) :
      Term m d B c (f x) (f z)

variable {m d : ℕ} {B c x z : ℝ}

def factor (d : ℕ) (B : ℝ) := B * d * B^d * B

theorem factor_nonneg (d : ℕ) (hB : 1 ≤ B) : 0 ≤ factor d B := by
  unfold factor
  positivity

theorem Term.error (h : Term m d B c x z) (hB : 1 ≤ B) :
    |x-z| ≤ factor d B * (m+1:ℝ)^d * exp (-c*m) := by
  cases h with
  | @matched n E _ _ f u v hn hf hu hv he =>
    have hp : max ‖u‖ ‖v‖ ^ (n-1) ≤ B^d := by
      refine (pow_le_pow_left₀ (by positivity) (max_le hu hv) _).trans ?_
      exact pow_le_pow_right₀ hB (by omega)
    have ht := f.norm_image_sub_le u v
    rw [Fintype.card_fin,Real.norm_eq_abs] at ht
    refine ht.trans ?_
    calc
      _ ≤ B * (m+1:ℝ)^d * d * B^d * (B * exp (-c*m)) :=
        mul_le_mul (mul_le_mul (mul_le_mul hf (Nat.cast_le.mpr hn) (by positivity)
          (by positivity)) hp (by positivity) (by positivity)) he (norm_nonneg _) (by positivity)
      _ = _ := by unfold factor; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
