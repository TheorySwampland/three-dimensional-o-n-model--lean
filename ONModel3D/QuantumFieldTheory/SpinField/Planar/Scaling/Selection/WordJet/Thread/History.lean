module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact prefix weights come from the local histories of the two
real laws. The logarithmic comparison is only used for real masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Real Finset
open Meet.Sparse
open scoped Classical

variable (H : History) {x : H.law.Ω} {τ ε : ℝ}

def ratio (M : Marginal H.law) (x : H.law.Ω) : ℝ :=
  M.data.p (M.read x) / M.data.q (M.read x)

def weights (x : H.law.Ω) : Chain ℝ where
  full i := exp (∑ j ∈ range i, (H.step j).increment x)
  added i := ratio H (H.step i).joint x
  near i := ratio H (H.step i).prior x

@[simp] theorem initial (x : H.law.Ω) : (weights H x).full 0 = 1 := by simp [weights]

theorem exp_le_two {u : ℝ} (hu : |u| ≤ 1/4) : exp u ≤ 2 := by
  have h := Real.abs_exp_sub_one_le (hu.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  linarith only [hu, (le_abs_self _).trans h]

theorem prefix_log (hx : x ∈ H.good τ) (hτ : 0 ≤ τ) {i : ℕ} (hi : i ≤ H.length) :
    |∑ j ∈ range i, (H.step j).increment x| ≤ H.length * (2*τ) := by
  obtain ⟨h, hs⟩ := mem_filter.mp hx
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (j) (hj : j ∈ range i) :=
    ((H.step j).log_increment h (hs j ((mem_range.mp hj).trans_le hi))).2.2.2
  refine (sum_le_sum ht).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)

theorem balanced (hx : x ∈ H.good τ) (hτ : 0 ≤ τ) (hu : τ ≤ 1/4)
    (hs : H.length * (2*τ) ≤ 1/4) :
    (weights H x).Balanced H.length := by
  obtain ⟨h, ht⟩ := mem_filter.mp hx
  intro i hi
  obtain ⟨h₁, h₂, he⟩ := (H.step i).joint.accepted h (ht i hi).1
  obtain ⟨h₃, h₄, _⟩ := (H.step i).prior.accepted h (ht i hi).2
  have ha : 0 < ratio H (H.step i).joint x := div_pos h₁ h₂
  have hb : 0 < ratio H (H.step i).prior x := div_pos h₃ h₄
  constructor
  · simp only [weights, sum_range_succ, exp_add]
    have hinc : (H.step i).increment x =
        log (ratio H (H.step i).joint x) - log (ratio H (H.step i).prior x) := rfl
    rw [hinc, exp_sub, exp_log ha, exp_log hb, mul_assoc, div_mul_cancel₀ _ hb.ne']
  · change |log (ratio H (H.step i).joint x)| ≤ τ at he
    have hbound := exp_le_two (he.trans hu)
    rw [exp_log ha] at hbound
    have hcap := exp_le_two ((prefix_log H hx hτ hi.le).trans hs)
    simp only [weights, abs_mul, abs_of_pos (exp_pos _), abs_of_pos ha]
    exact (mul_le_mul hcap hbound ha.le (by norm_num)).trans_eq (by norm_num)

theorem endpoint (hx : x ∈ H.good τ) (hs : H.length * (2*τ) ≤ 1/4)
    (hp : 0 < H.law.p x) (hq : 0 < H.law.q x) (he : ε ≤ 1)
    (hlog : |log (H.law.p x / H.law.q x) - H.total x| ≤ ε) :
    |H.law.p x / H.law.q x - (weights H x).full H.length| ≤ 4 * ε := by
  have ht := exp_le_two ((H.log_sum hx).2.2.2.trans hs)
  have hd := (Real.abs_exp_sub_one_le (hlog.trans he)).trans
    (mul_le_mul_of_nonneg_left hlog (by norm_num))
  rw [exp_sub, exp_log (div_pos hp hq), div_sub_one (exp_pos _).ne', abs_div,
    abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)] at hd
  have he' := (abs_nonneg _).trans hlog
  exact hd.trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*ε)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
