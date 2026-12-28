module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Transpose
import Mathlib.Tactic.Ring

/-! The diagonal pairing of the first reverse coefficient equals
the mean posterior variance. The input law may itself be a mixture.
Only the weights before that mixture enter the change tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Finset
open scoped Classical

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (q : Law X) (K : X → Law Y) (g : X → ℝ)

def weights (y : Y) (x : X) := q.mass x * (K x).mass y

theorem positive (y : Y) (x : X) : 0 < weights q K y x :=
  mul_pos (q.positive x) ((K x).positive y)

theorem variance :
    q.mean (fun x => (g x - q.mean g)^2) =
      q.mean (fun x => g x * g x) - q.mean g * q.mean g := by
  have h : (fun x => (g x - q.mean g)^2) =
      (fun x => g x * g x - g x * q.mean g - (q.mean g * g x - q.mean g * q.mean g)) := by
    ext x
    ring
  rw [h,Law.mean_sub,Law.mean_sub,Law.mean_mul_const,Law.mean_sub,Law.mean_const_mul,
    Law.mean_const,sub_self,sub_zero]

theorem diagonal :
    Coefficient.feedback q K g g =
      q.mean (fun x => g x ^ 2) -
        (q.bind K).mean (fun y => ((q.posterior K y).mean g)^2) := by
  simp only [Coefficient.feedback_apply,Law.mean_sub,Law.posterior_average,sq]

theorem posterior :
    Coefficient.feedback q K g g =
      ∑ y, ∑ x, weights q K y x * (g x - (q.posterior K y).mean g)^2 := by
  rw [Coefficient.feedback_apply,Law.mean]
  refine sum_congr rfl fun y _ => ?_
  rw [← variance,Law.posterior_mean,Law.mean]
  exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

variable (J : Finset I) (e : I → Equiv.Perm X)

theorem marginal : ∑ y, energy (weights q K y) J e g = energy q.mass J e g := by
  unfold energy cost
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  simp only [weights,← mul_sum,Law.total,mul_one]

variable (π : Law Z) (P : Z → Law X)

theorem average (y : Y) (u : X → ℝ) :
    π.mean (fun z => ∑ x, weights (P z) K y x * u x) =
      ∑ x, weights (π.bind P) K y x * u x := by
  rw [π.mean_sum univ (fun x z => weights (P z) K y x * u x)]
  simp only [weights,Law.mean_mul_const,Law.bind_mass]

theorem mixture (y : Y) :
    π.mean (fun z => energy (weights (P z) K y) J e g) =
      energy (weights (π.bind P) K y) J e g := by
  unfold energy
  rw [π.mean_sum J (fun i z => cost (weights (P z) K y) (e i) g)]
  exact sum_congr rfl fun i _ => average K π P y (fun x => (change (e i) g x)^2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
