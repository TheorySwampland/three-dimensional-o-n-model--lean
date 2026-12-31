module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A high order estimate on bounded tests improves a coarse signed
price to a small signed price. The input moment is doubled only once,
after making the estimate uniform in the support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_moment cut_bound)
open Reverse (Test Row Cost lift normAt normAt_bound normAt_nonneg)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {s n a b k : ℕ} {B D y : ℝ} {F : Row A s}

def Small (F : Row A s) (b : ℕ) (D : ℝ) : Prop :=
  ∀ n (h : n ≤ s) (f : Test A n), (∀ x, |f x| ≤ 1) → |F (lift h f)| ≤ D*(1+n)^b

theorem upgrade (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hy : 0 < y)
    (h : Cost p k a B F) (h' : Small F b D) :
    Cost p (2*k) (max a b) (B*y+D/y) F := by
  refine ⟨h.zero,fun n hn f => ?_⟩
  refine Dual.unit hp (by omega : 2 ≤ 2*k) (F.comp (lift hn)) (fun g hg => ?_) f
  let u : Test A n := fun x => cut y⁻¹ (g x)
  have h₁ : normAt p k (g-u) ≤ y := by
    have he := cut_moment (p := p) (inv_pos.mpr hy) g hk 1
    rw [pow_one,div_inv_eq_mul] at he
    have hm := (Ring.moment_iff hp (by omega : 0 < 2*k) g).mp hg
    exact he.trans (mul_le_of_le_one_left hy.le (pow_le_one₀ (normAt_nonneg _ _ _) hm))
  have h₂ : |F (lift hn u)| ≤ D*(1+n)^b/y := by
    have hu (x) : |(y • u) x| ≤ 1 := by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hy]
      exact (mul_le_mul_of_nonneg_left (cut_bound (inv_pos.mpr hy).le _) hy.le).trans_eq
        (mul_inv_cancel₀ hy.ne')
    have hc := h' n hn _ hu
    rw [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos hy,mul_comm y] at hc
    exact (le_div_iff₀ hy).mpr hc
  change |F (lift hn g)| ≤ _
  have he : F (lift hn g) = F (lift hn (g-u)) + F (lift hn u) := by
    rw [map_sub,map_sub,sub_add_cancel]
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((h.bound _ hn _).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) h₂).trans ?_)
  rw [add_mul]
  have hn' : 1 ≤ 1+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply add_le_add
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (le_max_left _ _)) (by positivity)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hn' (le_max_right _ _)) hD) hy.le

theorem wide (hB : 0 ≤ B) (h : Cost p k a B F) (hn : n ≤ s)
    (f : Test A n) (hf : ∀ x, |f x| ≤ 1) (b : ℕ)
    (hd : B ≤ D*(1+n)^b) :
    |F (lift hn f)| ≤ D*(1+n)^(b+a) := by
  rw [pow_add,← mul_assoc]
  exact (h.bound n hn f).trans ((mul_le_of_le_one_right
    (by positivity) (normAt_bound p k zero_le_one hf)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
