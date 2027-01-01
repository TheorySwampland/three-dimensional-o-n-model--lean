module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Joint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Center an arbitrary hidden observation by the finite conditional
expectation before using the wall estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Model

variable (M : Model (↥S → A)) (V : Kernel (↥S → A) J)

def fluctuation (f : J → ℝ) (i : I) (l : J) :=
  f l - ∑ a, M.conditional Y V i a * f a

theorem fluctuation_le {f : J → ℝ} (hf : ∀ l, |f l| ≤ 1) (i : I)
    (hi : 0 < M.charge Y i) (l : J) : |M.fluctuation Y V f i l| ≤ 2 := by
  have he : |∑ a, M.conditional Y V i a * f a| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (M.conditional_total Y V i hi).le)
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul,abs_of_nonneg (M.conditional_nonneg Y V i a)]
    exact mul_le_of_le_one_right (M.conditional_nonneg Y V i a) (hf a)
  exact (abs_sub _ _).trans ((add_le_add (hf l) he).trans_eq (by norm_num))

theorem fluctuation_zero (f : J → ℝ) (i : I) (hi : 0 < M.charge Y i) :
    M.mass (fun x => Y.prob x i * ∑ l, V.prob x l * M.fluctuation Y V f i l) = 0 := by
  have h₁ : M.mass (fun x => Y.prob x i * ∑ l, V.prob x l * M.fluctuation Y V f i l) =
      ∑ l, M.charge (Y.join V) (i,l) * M.fluctuation Y V f i l := by
    simp only [charge,mass,Kernel.join,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [h₁]
  let a := fun l => M.charge (Y.join V) (i,l)
  let v := ∑ l, M.conditional Y V i l * f l
  change ∑ l, a l * (f l - v) = 0
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  change ∑ l, a l * f l - (∑ l, M.charge (Y.join V) (i,l)) * v = 0
  rw [M.left,sub_eq_zero]
  unfold v conditional
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hi.ne']

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
