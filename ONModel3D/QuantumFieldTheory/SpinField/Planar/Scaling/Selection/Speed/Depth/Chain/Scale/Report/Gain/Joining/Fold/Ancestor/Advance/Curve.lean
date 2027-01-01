module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Value

/-! Pair the real average with the outgoing positive-degree rows on the same curve as the field. -/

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

variable {A : Type} {s d n : ℕ}

variable (y : ℕ → Pair A s)

theorem curved (n : ℕ) (t : ℝ) (z : Word A s) :
    Grade.curve n (delay (fun j => (y j).2) z) t = (Jet.curve y n t).2 (Pi.single z 1) := by
  rw [Jet.curve,Prod.snd_sum,LinearMap.sum_apply,Grade.curve,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Prod.smul_snd,LinearMap.smul_apply,smul_eq_mul,delay_succ]

theorem entry_link (R : Reverse.Row A s) (z : Word A s) (n : ℕ) :
    Grade.linked n (value R (fun j => (y j).2) z,fun t =>
      C (R (Pi.single z 1)) + Grade.ray ((Jet.curve y n t).2 (Pi.single z 1))) := by
  have hc := (Grade.link (Grade.one n)).smul (R (Pi.single z 1))
  have hv := Grade.curve_link (delay_zero (fun j => (y j).2) z) n
  simp_rw [curved y] at hv
  have he (a : ℝ) : a • (1 : Grade.Pair) = (C a,fun _ => C a) := by
    apply Prod.ext
    · change a • (1 : Direction) = C a
      rw [smul_eq_C_mul,mul_one]
    funext t
    change a • (1 : Direction) = C a
    rw [smul_eq_C_mul,mul_one]
  rw [he] at hc
  exact hc.add hv

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
