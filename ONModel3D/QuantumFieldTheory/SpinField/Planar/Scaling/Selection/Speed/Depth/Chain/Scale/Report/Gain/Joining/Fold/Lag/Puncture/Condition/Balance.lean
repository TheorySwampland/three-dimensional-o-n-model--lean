module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
import Mathlib.Tactic.Ring

/-! The variation of one terminal forecast is its conditional covariance with the centered charge. It may be removed across an exterior gap, or combined with the leading response across an interior gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def variation (M Z : Ω → Direction) :=
  forecast Q T (M * Z) - forecast Q T M * forecast Q T Z

omit [Fintype Ω] in
theorem report_one : report T 1 = 1 := by
  funext a
  simp only [report,Pi.one_apply,mul_one,← map_sum,T.total,map_one]

omit [Fintype Ω] in
theorem report_sub (f g : Y → Direction) :
    report T (f-g) = report T f - report T g := by
  funext a
  simp only [report,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem plain (M O : Ω → Direction) :
    Q.law (O * report T (forecast Q T M)) - Q.law (O * M) =
      -difference Q T 1 M O := by
  rw [difference,report_one,one_mul,one_mul,neg_sub,mul_comm O,mul_comm O]

theorem remove (ht : ∀ o, 0 < Q.charge T o) (M Z O : Ω → Direction) :
    Q.law (O * report T (variation Q T M Z)) =
      difference Q T (forecast Q T O) M Z := by
  have h₁ : Q.law (report T (forecast Q T O) * (M*Z)) =
      Q.law (report T (forecast Q T (M*Z)) * O) := by
    rw [← project Q T ht,← project Q T ht (forecast Q T (M*Z)),mul_comm]
  have h₂ : Q.law (report T (forecast Q T O * forecast Q T M) * Z) =
      Q.law (report T (forecast Q T M * forecast Q T Z) * O) := by
    rw [← project Q T ht,← project Q T ht (forecast Q T M * forecast Q T Z),
      mul_assoc,mul_comm (forecast Q T O)]
  rw [difference,mul_assoc,h₁,h₂,variation,report_sub,mul_comm O,sub_mul,Relay.Truncate.subtract]

theorem restore (M Z O : Ω → Direction) :
    Q.law (O * report T (forecast Q T M) * Z) +
      Q.law (O * report T (variation Q T M Z)) - Q.law (O * (M*Z)) =
      difference Q T (forecast Q T M) Z O - difference Q T 1 (M*Z) O := by
  rw [variation,report_sub,mul_sub,Relay.Truncate.subtract,difference,difference,report_one,one_mul,one_mul,
    mul_comm O (report T (forecast Q T M)),mul_right_comm (report T (forecast Q T M)) O Z,
    mul_comm O (report T (forecast Q T (M*Z))),
    mul_comm O (report T (forecast Q T M * forecast Q T Z)),mul_comm O (M*Z)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
