module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! After summing by insertion order the two differentiated terms cancel. A single integrated defect remains at each positive degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset
open Acceleration.Start (Operation)
open Precision.Shuffle (splitAt advance follows sign)
open scoped Classical

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Operation G} {n k : ℕ} {T U : ℕ → ℕ → G →ₗ[ℝ] ℝ}

def signed (T : ℕ → ℕ → G →ₗ[ℝ] ℝ) (P : ℕ → ℕ → G) (m : ℕ) :=
  splitAt m fun k j => sign k * value T P k j

theorem sign_step (k : ℕ) : ((k+1:ℕ):ℝ) * sign (k+1) = -sign k := by
  rw [sign,sign,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem Forced.integrate (h : Forced D n T U) {P : ℕ → ℕ → G}
    (hp : follows n D P) {m : ℕ} (hm : m < n) :
    ((m+1:ℕ):ℝ) * signed T P (m+1) = -signed U P m := by
  rw [signed,← smul_eq_mul,Precision.Shuffle.derivative m
    (fun k j => sign k * value T P k j),signed,splitAt,splitAt,← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,sign_step,
    h.derivative hp (show k < n by omega)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
