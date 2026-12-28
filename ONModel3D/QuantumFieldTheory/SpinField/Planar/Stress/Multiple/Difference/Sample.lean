module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Commute

/-!
# One coordinate of the orthant

Above the initial layers, taking differences of the sampled sequence
amounts to taking radial differences before sampling.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {ι U E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def width (x : ℝ) (n : ℕ) : ℝ := x / 2 ^ n

theorem width_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < width x n := by
  unfold width
  positivity

theorem width_le {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hm : m ≤ n) :
    width x n * 2 ^ m ≤ x := by
  unfold width
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) hx

theorem double_width (x : ℝ) {n : ℕ} (hn : 0 < n) :
    width x n * 2 = width x (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [width, pow_succ, Nat.succ_sub_one]
    field_simp

def factors (i : ι) (l : List ℝ) : List (ι × ℝ) :=
  l.map fun d => (i, (2 : ℝ) ^ (-d))

theorem sample (i : ι) (l : List ℝ) (f : (ι → ℕ) → U → E)
    (n : ι → ℕ) (x : U) (t : ℝ) (g : ℝ → E)
    (hf : ∀ m, f (Function.update n i m) x = g (width t m)) (hn : l.length ≤ n i) :
    Summation.applyList (factors i l) f n x = applyList l g (width t (n i)) := by
  induction l generalizing n with
  | nil =>
    have he := hf (n i)
    rw [Function.update_eq_self] at he
    exact he
  | cons d l ih =>
    have hn' : 0 < n i := by simp only [List.length_cons] at hn; omega
    have h₁ := ih n hf (by simp only [List.length_cons] at hn; omega)
    have h₂ := ih (Function.update n i (n i - 1))
      (fun m => by rw [Function.update_idem]; exact hf m)
      (by rw [Function.update_self]; simp only [List.length_cons] at hn; omega)
    rw [Function.update_self, ← double_width t hn'] at h₂
    change Summation.D i ((2 : ℝ) ^ (-d)) (Summation.applyList (factors i l) f) n x = _
    rw [Summation.D_apply, ite_eq_left hn', Pi.sub_apply, Pi.smul_apply, h₁, h₂]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
