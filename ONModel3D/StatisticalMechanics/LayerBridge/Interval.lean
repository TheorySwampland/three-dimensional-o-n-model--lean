module

public import ONModel3D.StatisticalMechanics.LayerBridge.Padding
public import ONModel3D.StatisticalMechanics.Lateral.Product

/-! Edge observables on the inner interval in ising-ii/lateral.md, lines 57–66.
Each of the two extra intervals carries the constant factor one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Lateral

theorem product_one (N : ℕ+) (k : Fin 3) (B : Finset Site) (s : ℤ) (n : ℕ) :
    product (N := N) k B (fun _ => 1) s n = 1 := by
  ext σ
  simp [product_apply]

variable {N : ℕ+} (k : Fin 3) (B : Finset Site) (U : ℤ → C(Pattern N B × Pattern N B, ℝ))

theorem product_add (s : ℤ) (l m : ℕ) (σ : SpinConfiguration N) :
    product k B U s (l + m) σ = product k B U s l σ * product k B U (s + l) m σ := by
  simp only [product_apply, Finset.prod_range_add, Nat.cast_add, add_assoc]

theorem product_pad (s : ℤ) (m r : ℕ) :
    product k B (pad U s m) (s - r) (r + m + r) = product k B U s m := by
  ext σ
  have side (t : ℤ) (h : t + r ≤ s ∨ s + m ≤ t) :
      product k B (pad U s m) t r σ = 1 := by
    rw [product_apply]
    refine Finset.prod_eq_one fun l hl => ?_
    have hlt := Finset.mem_range.mp hl
    rw [pad, ite_eq_right (by omega), ContinuousMap.one_apply]
  rw [add_assoc r m r, product_add, sub_add_cancel, product_add k B _ s m r,
    side (s-r) (by omega), side (s+m) (by omega), one_mul, mul_one, product_apply, product_apply]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hlt := Finset.mem_range.mp hl
  rw [pad, ite_eq_left (by omega)]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
