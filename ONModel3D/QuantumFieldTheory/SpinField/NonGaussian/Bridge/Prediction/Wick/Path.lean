module

public import Mathlib.Algebra.BigOperators.Field

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Minor

/-! Simple paths with the terminal weight evaluated on the unused
labels. This real linear functional of the diagonal will be averaged
over the adaptive phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I]

def path (C : I → I → ℝ) (e : I → ℝ) (F : Finset I → ℝ) (S : Finset I) (i : I) : ℝ :=
  if _hi : i ∈ S then e i * F (S.erase i) +
    ∑ j ∈ S.erase i, C i j * path C e F (S.erase i) j else 0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem _hi

def paths (C : I → I → ℝ) (d e : I → ℝ) (F : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, d i * path C e F S i

variable {C : I → I → ℝ} {e d : I → ℝ} {F G : Finset I → ℝ} {S : Finset I} {i : I}

theorem path_in (hi : i ∈ S) :
    path C e F S i = e i * F (S.erase i) +
      ∑ j ∈ S.erase i, C i j * path C e F (S.erase i) j := by
  rw [path,dite_eq_left hi]

theorem path_out (hi : i ∉ S) : path C e F S i = 0 := by rw [path,dite_eq_right hi]

theorem path_nonneg (hc : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 ≤ e i)
    (hf : ∀ S, 0 ≤ F S) (S : Finset I) (i : I) : 0 ≤ path C e F S i := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hi : i ∈ S
    · rw [path_in hi]
      exact add_nonneg (mul_nonneg (he _) (hf _)) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hc _ _) (ih _ (Finset.erase_ssubset hi) j))
    rw [path_out hi]

theorem path_avg (C : I → I → ℝ) (e : I → ℝ) (F G : Finset I → ℝ)
    (S : Finset I) (i : I) :
    path C e (fun T => (F T+G T)/2) S i = (path C e F S i + path C e G S i)/2 := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hi : i ∈ S
    · rw [path_in hi,path_in (F := F) hi,path_in (F := G) hi]
      simp only [ih _ (Finset.erase_ssubset hi),← mul_div_assoc,mul_add,
        ← Finset.sum_div,Finset.sum_add_distrib]
      ring
    simp only [path_out hi,add_zero,zero_div]

theorem paths_avg (C : I → I → ℝ) (d e : I → ℝ) (F G : Finset I → ℝ) (S : Finset I) :
    paths C d e (fun T => (F T+G T)/2) S = (paths C d e F S + paths C d e G S)/2 := by
  simp only [paths,path_avg,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]

theorem path_continuous (C : I → I → ℝ) (e : I → ℝ) (S : Finset I) (i : I) :
    Continuous (fun F => path C e F S i) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hi : i ∈ S
    · simp only [path_in hi]
      exact (continuous_const.mul (continuous_apply _)).add
        (continuous_finsetSum _ fun j _ => continuous_const.mul
          (ih _ (Finset.erase_ssubset hi) j))
    simp only [path_out hi]
    exact continuous_const

theorem paths_continuous (C : I → I → ℝ) (d e : I → ℝ) (S : Finset I) :
    Continuous (fun F => paths C d e F S) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (path_continuous _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
