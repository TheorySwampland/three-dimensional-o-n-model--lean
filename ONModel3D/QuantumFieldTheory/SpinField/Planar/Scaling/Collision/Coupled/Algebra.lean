module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Algebra

/-! Each endpoint only evaluates allocations of its prescribed total
degree. Errors in these allocations propagate through the two linear
combinations with a factor controlled by each coefficient vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Collision.Evolution (combine size)

theorem combine_bound {e : Bool} {k : ℕ} {F G : ℕ → ℕ → ℝ} {E : ℝ} (v : ℝ × ℝ)
    (he : ∀ i j, i+j = k+k+2 → |F i j - G i j| ≤ E) :
    |combine e k v F - combine e k v G| ≤ 2 * size v * E := by
  have h := Evolution.combine_step (e := e) (k := k) (α := 0) (t := 0) (ε := E)
    (F := F) (G := G)
    (by simpa only [zero_mul, add_zero] using he (k+2) k (by omega))
    (by simpa only [zero_mul, add_zero] using he k (k+2) (by omega))
    (by simpa only [zero_mul, add_zero] using he (k+1) (k+1) (by omega)) v
  simpa only [Evolution.advance, Terminal.Matrix.step, zero_mul, add_zero, Prod.mk.eta] using h

theorem product_bound {k : ℕ} {F G : ℕ → ℕ → ℕ → ℕ → ℝ} {E : ℝ} (v w : ℝ × ℝ)
    (he : ∀ i j l m, i+j = 2 → l+m = k+k+2 → |F i j l m - G i j l m| ≤ E) :
    |product k v w F - product k v w G| ≤ 2 * size v * (2 * size w * E) := by
  unfold product
  exact combine_bound v fun i j hij => combine_bound w fun l m hlm => he i j l m hij hlm

theorem combine_sub (e : Bool) (k : ℕ) (v w : ℝ × ℝ) (F : ℕ → ℕ → ℝ) :
    combine e k (v - w) F = combine e k v F - combine e k w F := by
  simp [combine]
  ring

theorem combine_hom (e : Bool) (k : ℕ) (t : ℝ) (v : ℝ × ℝ) (F : ℕ → ℕ → ℝ) :
    combine e k (t • v) F = t * combine e k v F := by
  simp only [combine, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem continuous_product (k : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    Continuous (Function.uncurry (fun v w => product k v w F)) := by
  unfold Function.uncurry product combine
  fun_prop

theorem product_hom (k : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (t u : ℝ) (v w : ℝ × ℝ) :
    product k (t • v) (u • w) F = (t*u) * product k v w F := by
  simp only [product, combine_hom]
  unfold combine
  ring

theorem product_sub_left (k : ℕ) (v V w : ℝ × ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    product k (v - V) w F = product k v w F - product k V w F :=
  combine_sub false 0 v V _

theorem product_sub_right (k : ℕ) (v w W : ℝ × ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    product k v (w - W) F = product k v w F - product k v W F := by
  simp only [product, combine_sub]
  unfold combine
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
