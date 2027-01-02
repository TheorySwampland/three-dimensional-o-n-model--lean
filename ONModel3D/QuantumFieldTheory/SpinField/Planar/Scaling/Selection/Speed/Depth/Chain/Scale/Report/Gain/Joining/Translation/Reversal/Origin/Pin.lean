module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Centering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Observe
import Mathlib.Tactic.Ring

/-! Compare the two normalized readings on one fixed interior pattern before asking about arbitrary stopped observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow
open Filter
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Circuit.Roster (Words)
open Joining.Precision.Chart (valuation pull)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {κ B : Type} [Fintype B] {F : Frame κ} {M N i : ℕ}
    {u r H δ : ℝ} {m n : ℕ}
    (C : Course F B m n u r H δ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (G : ↥(box N) → B → E)

def difference (f : Word B N → ℝ) :=
  valuation O G f / valuation O G (fun _ => 1) -
    C.source (box N) f / C.source (box N) (fun _ => 1)

def pin (h : box M ⊆ box N) (p : Word B M) : Word B N → ℝ :=
  pull h (fun z => if z = p then 1 else 0)

def pinError (M : ℕ) (p : Word B M) :=
  if h : box M ⊆ box N then difference C O G (pin h p) else 0

def weightAt (x : Word B N) :=
  O (fun i => G i (x i)) / valuation O G (fun _ => 1) -
    C.numerator (box N) x / C.source (box N) (fun _ => 1)

theorem difference_eval (f : Word B N → ℝ) :
    difference C O G f = ∑ x, f x * weightAt C O G x := by
  unfold difference
  rw [valuation,C.source_eq,sum_div,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold weightAt; ring

theorem pin_decomposition (h : box M ⊆ box N) (f : Word B M → ℝ) :
    difference C O G (pull h f) = ∑ p, f p * pinError C O G M p := by
  simp only [pinError,dite_eq_left h,difference_eval,pin,Joining.Precision.Chart.pull,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let z : Word B M := fun i => x ⟨i.val,h i.property⟩
  rw [sum_eq_single_of_mem z (mem_univ z)]
  · rw [ite_eq_left (show (fun i : ↥(box M) => x ⟨i.val,h i.property⟩) = z from rfl),one_mul]
  intro p _ hp
  rw [ite_eq_right (Ne.symm hp),zero_mul,mul_zero]

theorem pin_bound (h : box M ⊆ box N) {f : Word B M → ℝ} (hf : ∀ p, |f p| ≤ 1) :
    |difference C O G (pull h f)| ≤ ∑ p, |pinError C O G M p| := by
  rw [pin_decomposition C O G h f]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
