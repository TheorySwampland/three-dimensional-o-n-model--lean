module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Control
public import UniqueCFT.Lattice.Report.Law
import Mathlib.Tactic.Ring

/-! Replacing a private letter and its center simultaneously
costs its squared amplitude times the variation of its law.
The constant and linear parts cancel identically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open UniqueCFT.Report (Law)

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]
    (p q : Law A) (X : A → E) {w L : ℝ}

def center := ∑ a, p.mass a • X a

def offset (a : A) := X a - center p X

theorem center_le (h : ∀ a, ‖X a‖ ≤ w) : ‖center p X‖ ≤ w := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans_eq (p.mean_const w))
  intro a _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p.positive a)]
  exact mul_le_mul_of_nonneg_left (h a) (p.positive a).le

theorem offset_le (h : ∀ a, ‖X a‖ ≤ w) (a : A) : ‖offset p X a‖ ≤ 2*w :=
  (norm_sub_le _ _).trans ((add_le_add (h a) (center_le p X h)).trans_eq (two_mul w).symm)

theorem center_change (h : ∀ a, ‖X a‖ ≤ w) :
    ‖center p X - center q X‖ ≤ w * ∑ a, |p.mass a - q.mass a| := by
  rw [center,center,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm w]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

theorem offset_change (h : ∀ a, ‖X a‖ ≤ w) (a : A) :
    ‖offset p X a - offset q X a‖ ≤ w * ∑ a, |p.mass a - q.mass a| := by
  rw [offset,offset,sub_sub_sub_cancel_left,norm_sub_rev]
  exact center_change p q X h

theorem linear_zero (D : E →L[ℝ] ℝ) :
    p.mean (fun a => D (offset p X a)) = 0 := by
  simp only [offset,map_sub,Law.mean_sub,Law.mean_const,center,map_sum,map_smul,smul_eq_mul]
  exact sub_self _

theorem cancel_linear (f : E → ℝ) (x : E) :
    p.mean (fun a => f (x + offset p X a)) =
      p.mean (fun a => error f x (offset p X a)) + f x := by
  simp only [error,Law.mean_sub,Law.mean_const,linear_zero,sub_zero,sub_add_cancel]

theorem mean_gap (g : A → ℝ) {C : ℝ} (h : ∀ a, |g a| ≤ C) :
    |p.mean g - q.mean g| ≤ C * ∑ a, |p.mass a - q.mass a| := by
  rw [Law.mean,Law.mean,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

theorem Control.replace {f : E → ℝ} (h : Control f L) (x : E)
    (hw : ∀ a, ‖X a‖ ≤ w) :
    |p.mean (fun a => f (x + offset p X a)) - q.mean (fun a => f (x + offset q X a))| ≤
      6*L*w^2 * ∑ a, |p.mass a - q.mass a| := by
  let d := ∑ a, |p.mass a - q.mass a|
  let G (r : Law A) (a : A) := error f x (offset r X a)
  obtain ⟨a⟩ := p.nonempty
  have hp := (norm_nonneg _).trans (hw a)
  have hs : |q.mean (G p) - q.mean (G q)| ≤ L*(2*w)*(w*d) := by
    rw [← Law.mean_sub]
    exact q.abs_mean_bound fun b =>
      (h.secant x (offset_le p X hw b) (offset_le q X hw b)).trans
        (mul_le_mul_of_nonneg_left (offset_change p q X hw b)
          (mul_nonneg h.nonneg (mul_nonneg zero_le_two hp)))
  have ht := mean_gap p q (G p) (fun b => h.error_le x (offset_le p X hw b))
  rw [cancel_linear,cancel_linear,add_sub_add_right_eq_sub]
  refine (abs_sub_le _ (q.mean (G p)) _).trans ((add_le_add ht hs).trans_eq ?_)
  unfold d
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
