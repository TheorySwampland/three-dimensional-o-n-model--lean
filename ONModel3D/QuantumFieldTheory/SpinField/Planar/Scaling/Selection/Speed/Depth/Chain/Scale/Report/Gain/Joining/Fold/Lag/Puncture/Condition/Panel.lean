module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Balance

/-! Read the first variation from the same private gates, keeping the original normalization of every marker fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {Y : ι → Type}
    [∀ i, Fintype (Y i)] (Q : Model Ω) (T : ∀ i, Kernel Ω (Y i))
    (M : ι → Ω → Direction) (Z : Ω → Direction)

def predicted (i : ι) := report (T i) (forecast Q (T i) (M i))

def others (i : ι) := ∏ b ∈ univ.erase i, predicted Q T M b

def leading := Q.law ((∏ i, predicted Q T M i) * Z)

def term (i : ι) := Q.law (others Q T M i * report (T i) (variation Q (T i) (M i) Z))

def response := leading Q T M Z + ∑ i, term Q T M Z i

theorem leading_eq (i : ι) :
    leading Q T M Z = Q.law (others Q T M i * report (T i) (forecast Q (T i) (M i)) * Z) := by
  rw [leading,← prod_erase_mul _ (predicted Q T M) (mem_univ i)]
  rfl

theorem response_eq (i : ι) :
    response Q T M Z = leading Q T M Z + term Q T M Z i +
      ∑ b ∈ univ.erase i, term Q T M Z b := by
  rw [response,← add_sum_erase _ (term Q T M Z) (mem_univ i),add_assoc]

theorem charged_plain (i : ι) :
    leading Q T M Z - Q.law (others Q T M i * (M i * Z)) =
      -difference Q (T i) 1 (M i) (others Q T M i * Z) := by
  rw [leading_eq Q T M Z i,mul_right_comm (others Q T M i) _ Z,
    mul_comm (M i) Z,← mul_assoc]
  exact plain Q (T i) (M i) (others Q T M i * Z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
