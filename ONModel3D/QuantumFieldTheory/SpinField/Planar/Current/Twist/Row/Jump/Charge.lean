module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Line

/-! Sum over all windows chosen before stopping, allowing different
initial residual tables. The new site weights use only the retained
parts of those windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge Chain
open Scaling.Thermal.Length.Weak.Loss (damage)

variable {α β ζ : Type} [DecidableEq α]
    (Z : Finset ζ) (U : ζ → Finset α) (w : ζ → ℝ)

def load (i : α) : ℝ := ∑ z ∈ Z, if i ∈ U z then w z else 0

theorem load_nonneg (hw : ∀ z ∈ Z, 0 ≤ w z) (i : α) : 0 ≤ load Z U w i :=
  Finset.sum_nonneg fun z hz => ite_nonneg (hw z hz) le_rfl

theorem load_sum {A : Finset α} (hu : ∀ z ∈ Z, U z ⊆ A) (f : α → ℝ) :
    (∑ z ∈ Z, w z * ∑ i ∈ U z, f i) = ∑ i ∈ A, load Z U w i * f i := by
  simp only [load,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he : A.filter (fun i => i ∈ U z) = U z := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hu z hz hi,hi⟩⟩
  rw [← Finset.sum_filter, he, Finset.mul_sum]

theorem load_bound {A : Finset α} (hu : ∀ z ∈ Z, U z ⊆ A)
    (hw : ∀ z ∈ Z, 0 ≤ w z) {N : ℝ} (hn : ∀ z ∈ Z, ((U z).card:ℝ) ≤ N) :
    ∑ i ∈ A, load Z U w i ≤ (∑ z ∈ Z, w z) * N := by
  have he := load_sum Z U w hu (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at he
  rw [← he,Finset.sum_mul]
  exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hn z hz) (hw z hz)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (P : α → I) (F : Finset β) (Q : β → I)
    (T : ζ → Finset α) (p : ζ → I → ℝ) (q : I → ℝ) (y : I)
    {A : Finset α} {L M N C : ℝ}

def charge : ℝ := ∑ z ∈ Z, w z *
    ∑ v ∈ F, see G q y (Q v) (damage G (p z) (T z) P)

theorem charge_le (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hw : ∀ z ∈ Z, 0 ≤ w z) (hu : ∀ z ∈ Z, U z ⊆ A)
    (ht : ∀ z ∈ Z, U z ⊆ T z)
    (hn : ∀ z ∈ Z, ((U z).card:ℝ) ≤ N)
    (hh : ∀ z ∈ Z, ∀ i ∈ T z, ∑ j ∈ T z, response G q (P i) (P j) ≤ C)
    (hm : ∀ i ∈ A, ∑ v ∈ F, response G q (P i) (Q v) ≤ M)
    (hp : ∀ z ∈ Z, damage G (p z) (T z) P q + 2 * ((T z \ U z).card:ℝ) * C ≤ L) :
    charge Z w G P F Q T p q y ≤
      (∑ z ∈ Z, w z) * ((∑ v ∈ F, response G q y (Q v)) * L) +
        N * M * ∑ i ∈ A, load Z U w i * response G q y (P i) := by
  have hy : 0 ≤ ∑ v ∈ F, response G q y (Q v) := Finset.sum_nonneg fun _ _ => response_nonneg ..
  rw [← load_sum Z U w hu (fun i => response G q y (P i)), Finset.sum_mul,
    Finset.mul_sum _ _ (N * M), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_left_comm (N*M), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw z hz)
  have he := stopped_sum G P hq (ht z hz) (hh z hz)
    (le_refl (damage G (p z) (T z) P q)) y F Q (fun i hi => hm i (hu z hz hi))
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (hp z hz) hy)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn z hz) hM)
      (Finset.sum_nonneg fun _ _ => response_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
