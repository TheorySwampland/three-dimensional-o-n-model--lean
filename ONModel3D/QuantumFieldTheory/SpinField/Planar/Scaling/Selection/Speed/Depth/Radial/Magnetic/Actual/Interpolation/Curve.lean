module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Extract
import Mathlib.Tactic.Ring

/-! Restrict a list of input coefficients to the top direction or the
lower polynomial curve. The latter is the input used by the finite update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Letter.Center (modes term_modes)
open Posterior (ray ray_zero ray_term single_apply)

def curve (h : ℕ → E) (n : ℕ) (t : ℝ) :=
  ∑ i : Fin n, t^(i.val+1) • h i.val

def inputs (h : ℕ → E) (n : ℕ) : Series (Fin (n+1)) E :=
  modes (fun i => h i.val) X

theorem inputs_zero (h : ℕ → E) (n : ℕ) : term 0 (inputs h n) = 0 :=
  Letter.Center.modes_zero _

theorem pull_inputs (h : ℕ → E) {a : Fin (n+1) → MvPowerSeries Unit ℝ}
    (ha : ∀ i, constantCoeff (a i) = 0) (k : ℕ) :
    term (Finsupp.single () k) (pull a (inputs h n)) =
      ∑ i, coeff (Finsupp.single () k) (a i) • h i.val := by
  have he : pull a (inputs h n) = ∑ i, a i • embed (h i.val) := by
    simp only [inputs,modes,map_sum,Axis.pull_smul ha,Axis.pull_embed ha,
      subst_X (hasSubst_of_constantCoeff_zero ha)]
  rw [he,← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← Series.evaluate_coeff,map_sum,map_sum,map_sum]
  simp only [evaluate_smul,Series.evaluate_embed,coeff_mul_C,map_smul,smul_eq_mul,sub_self]

theorem pull_line (h : ℕ → E) (w : Fin (n+1) → ℝ) :
    pull (line w) (inputs h n) = ray (∑ i, w i • h i.val) := by
  apply Series.ext
  intro d
  rw [← single_apply d,pull_inputs h (line_zero w),ray_term]
  simp [line,coeff_C_mul,coeff_X,ite_smul,Finset.sum_ite_irrel]

theorem pull_top (h : ℕ → E) (n : ℕ) :
    pull (line (top n)) (inputs h n) = ray (h n) := by
  rw [pull_line]
  simp [top,Pi.single_apply,ite_smul]

theorem pull_lower (h : ℕ → E) (n : ℕ) (t : ℝ) :
    pull (line (lower n t)) (inputs h n) = ray (curve h n t) := by
  rw [pull_line,Fin.sum_univ_castSucc]
  simp [lower,curve]

theorem input_degree (h : ℕ → E) (hk : k ≤ n) :
    term (Finsupp.single () (k+1)) (pull (path n) (inputs h n)) = h k := by
  rw [pull_inputs h (fun _ => path_zero _)]
  have he (i : Fin (n+1)) : Finsupp.single () (k+1) = Finsupp.single () (i.val+1) ↔ k=i.val :=
    ⟨fun h => by simpa using congrArg Finsupp.degree h,fun h => by rw [h]⟩
  simp only [path,coeff_X_pow,he,ite_smul,
    one_smul,zero_smul]
  exact (sum_eq_single_of_mem (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (n+1)) (mem_univ _)
    (fun i _ hi => ite_eq_right (fun he => hi (Fin.ext he.symm)))).trans (ite_eq_left rfl)

theorem cut (h : ℕ → E) {H : Series Unit E} (h₀ : term 0 H = 0)
    (hh : ∀ n, term (Finsupp.single () (n+1)) H = h n) (n : ℕ) :
    Letter.Center.Same (n+2) H (pull (path n) (inputs h n)) := by
  intro d hd
  rw [← single_apply d] at hd ⊢
  rw [Finsupp.degree_single] at hd
  generalize d () = l at hd ⊢
  cases l with
  | zero => rw [Finsupp.single_zero,h₀,Axis.pull_initial,inputs_zero]
  | succ k => rw [hh,input_degree h (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
