module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the symmetric log moment to the actual mixture contrast
of a growing cylinder. The probability floors only cost a factor
linear in the number of fine sites before taking powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Reference Reading Finset

theorem log_contrast {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |Real.log (p/q)| ≤ (2 + |Real.log (p/q)|) * |contrast p q| := by
  have hu (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
      |Real.log (a/b)| * (a+b) ≤ (2+|Real.log (a/b)|) * |a-b| := by
    have hl := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [le_sub_iff_add_le,le_div_iff₀ hb] at hl
    rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hb).mpr hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [hl]
  rw [contrast,abs_div,abs_of_pos (add_pos hp hq),← mul_div_assoc,le_div_iff₀ (add_pos hp hq)]
  rcases le_total q p with h | h
  · exact hu _ _ hp hq h
  have he := hu _ _ hq hp h
  rwa [← inv_div,Real.log_inv,abs_neg,abs_sub_comm q p,add_comm q p] at he

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ : ℝ}

def table (q : Letters A) (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) : Law (↥S → A) :=
  ⟨entries q S,hq S,Reading.total q S⟩

def loss (κ : ℝ) (S : Finset Site) := 2 + S.card * |Real.log κ|

theorem loss_nonneg (κ : ℝ) (S : Finset Site) : 0 ≤ loss κ S := by
  unfold loss
  positivity

theorem floor_log (hκ : 0 < κ) (hq : Lower q κ) (S : Finset Site) (x : ↥S → A) :
    -(S.card * |Real.log κ|) ≤ Real.log (entries q S x) ∧ Real.log (entries q S x) ≤ 0 := by
  have hm := Real.log_le_log (pow_pos hκ _) (hq.entries S x)
  rw [Real.log_pow] at hm
  refine ⟨le_trans ?_ hm,Real.log_nonpos (positive hq hκ _ _).le
    ((table q (positive hq hκ) S).le_one x)⟩
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg _)

theorem compare (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (S : Finset Site) (x : ↥S → A) :
    |Real.log (entries p S x / entries q S x)| ≤
      loss κ S * |contrast (entries p S x) (entries q S x)| := by
  have h₁ := positive hp hκ S x
  have h₂ := positive hq hκ S x
  refine (log_contrast h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (abs_nonneg _))
  rw [Real.log_div h₁.ne' h₂.ne']
  obtain ⟨a,b⟩ := floor_log hκ hp S x
  obtain ⟨c,d⟩ := floor_log hκ hq S x
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩

theorem mixture (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (S : Finset Site) (m : ℕ) :
    moment (table q (positive hq hκ) S)
      (logChange (table p (positive hp hκ) S) (table q (positive hq hκ) S)) m ≤
      2 * (loss κ S)^m * (record p q S).moment m := by
  rw [symmetric,Law.mean,Law.mean,← sum_add_distrib,Pair.moment,mul_sum]
  refine sum_le_sum fun x _ => ?_
  change entries q S x * |Real.log (entries p S x / entries q S x)|^m +
      entries p S x * |Real.log (entries p S x / entries q S x)|^m ≤
    2 * loss κ S ^ m *
      ((entries p S x + entries q S x) / 2 * |contrast (entries p S x) (entries q S x)|^m)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (compare hκ hp hq S x) m) (add_pos (positive hq hκ S x) (positive hp hκ S x)).le).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
