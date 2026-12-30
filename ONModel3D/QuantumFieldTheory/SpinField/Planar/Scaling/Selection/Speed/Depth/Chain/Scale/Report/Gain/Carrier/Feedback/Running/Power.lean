module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Detector
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second moment controls a finite detector linearly, and
controls higher even moments by a fixed root of the distance. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory Reference
open Selection.Meet (Pair contrast)
open Selection.Meet.Reading (project record)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a J : ℕ} {p q : Letters A} {d : ℝ}

theorem distance_raise (hJ : 1 ≤ J) (hd : 0 ≤ d) (h : distance 2 a p q ≤ d^J) :
    distance (2*J) a p q ≤ d := by
  refine ciSup_le fun n => ?_
  let P := record p q (box n)
  let R := (1+(n:ℝ))^a
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hu : P.moment (2*J) ≤ P.moment 2 := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_
      (div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two)
    exact pow_le_pow_of_le_one (abs_nonneg _)
      (Report.abs_contrast_le_one (P.left x hx) (P.right x hx)) (by omega)
  have ha := distance_nonneg 2 a p q
  have hv : P.moment (2*J) ≤ (d*R)^(2*J) := by
    refine hu.trans ((moment_le (show 0 < 2 by omega) a p q n).trans ?_)
    rw [Nat.mul_comm 2 J,pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg hR'.le ha) ?_ 2
    rw [mul_pow,mul_comm]
    exact mul_le_mul h (le_self_pow₀ hR (by omega)) hR'.le (pow_nonneg hd J)
  have hp : 0 ≤ P.moment (2*J) := (Report.record_bounds _ _ _ _).1
  refine (div_le_iff₀ hR').mpr ?_
  exact (Real.rpow_le_rpow hp hv (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (Real.pow_rpow_inv_natCast (mul_nonneg hd hR'.le) (by omega))

private theorem entry_price (a : ℕ) (p q : Letters A) {N : ℕ} (x : Word A N) :
    |entries p (box N) x - entries q (box N) x| ≤ 2*((1+(N:ℝ))^a*distance 2 a p q) := by
  let P := record p q (box N)
  let w (z) := (P.p z + P.q z)/2
  have hw (z) (hz : z ∈ P.atoms) : 0 ≤ w z :=
    div_nonneg (add_nonneg (P.left z hz) (P.right z hz)) zero_le_two
  let g (z) := contrast (P.p z) (P.q z)
  have hx : x ∈ P.atoms := mem_univ _
  have hu := hw x hx
  have hv : w x ≤ 1 := by
    change (entries p (box N) x + entries q (box N) x)/2 ≤ 1
    linarith only [show entries p (box N) x ≤ 1 from measureReal_le_one,
      show entries q (box N) x ≤ 1 from measureReal_le_one]
  have he : entries p (box N) x - entries q (box N) x = 2*w x*g x := by
    change P.p x - P.q x = 2*((P.p x + P.q x)/2)*((P.p x-P.q x)/(P.p x+P.q x))
    rw [mul_div_cancel₀ _ two_ne_zero]
    by_cases hs : P.p x+P.q x = 0
    · rw [hs,zero_mul]
      linarith only [P.left x hx,P.right x hx,hs]
    rw [mul_div_cancel₀ _ hs]
  have h₁ : w x*|g x|^2 ≤ P.moment 2 :=
    single_le_sum (f := fun y => w y * |g y|^2)
      (fun y hy => mul_nonneg (hw y hy) (sq_nonneg _)) hx
  have h₂ : w x^2 ≤ w x := by rw [sq]; exact mul_le_of_le_one_right hu hv
  have h₃ := distance_nonneg 2 a p q
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = 2^2*(w x^2*|g x|^2) := by rw [he,sq_abs]; ring
    _ ≤ 2^2*(w x*|g x|^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (by norm_num)
    _ ≤ _ := by
      rw [mul_pow 2]
      exact mul_le_mul_of_nonneg_left
        (h₁.trans (moment_le (show 0 < 2 by omega) a p q N)) (by norm_num)

theorem detector_lipschitz (D : Detector A X) (a : ℕ) : ∃ C ≥ (1:ℝ), ∀ p q : Letters A,
    ‖D.read p - D.read q‖ ≤ C*distance 2 a p q := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box D.sites).exists
  let E (x : Word A N) := 2*(1+(N:ℝ))^a * ‖D.test (project hN x)‖
  refine ⟨max 1 (∑ x, E x),le_max_left _ _,?_⟩
  intro p q
  rw [Chain.detector_box_sub D hN]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (distance_nonneg _ _ _ _)))
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (entry_price a p q x) (norm_nonneg _)).trans_eq
    (by unfold E; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
