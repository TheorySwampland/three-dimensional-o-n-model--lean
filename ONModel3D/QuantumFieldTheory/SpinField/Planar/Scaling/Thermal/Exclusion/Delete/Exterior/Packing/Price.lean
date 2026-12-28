module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Increment

/-! Only the few centers with strictly reduced radii pay the loss
for insertion. The new point pays its own inverse cube separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E} {c : ℝ}

def price (S : Finset E) := ∏ x ∈ S, weight (radius S x)

theorem weight_pos {r : ℝ} (hr : 0 < r) : 0 < weight r := by unfold weight; positivity

theorem price_pos (S : Finset E) : 0 < price S :=
  Finset.prod_pos fun x _ => weight_pos (radius_pos S x)

theorem price_insert {y : E} (hc : 0 < c) (hy : Admits c S y) :
    price (insert y S) ≤ weight (gap S y) * (weight c ^ (shrinking S y).card * price S) := by
  have h := hy.new hc
  rw [price,Finset.prod_insert h,radius_new h,price,← Finset.prod_const,shrinking,
    Finset.prod_filter,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun x _ => (weight_pos (radius_pos _ x)).le) ?_)
    (weight_pos (gap_pos h)).le
  intro x hx
  rw [radius_insert (show x ≠ y from fun he => h (he ▸ hx))]
  split
  · rename_i hi
    rw [min_eq_right hi.le]
    have ht := weight_anti (mul_pos hc (radius_pos S x)) (hy x hx)
    simpa only [weight,mul_inv,mul_pow] using ht
  rename_i hi
  rw [min_eq_left (not_lt.mp hi),one_mul]

theorem price_step {F : Type*} [NormedAddCommGroup F]
    {T : Finset F} {y : F} {M : ℕ} (hc : 0 < c) (hu : c ≤ 1) (hy : Admits c T y)
    (hm : (shrinking T y).card ≤ M) :
    price (insert y T) ≤ weight (gap T y) * (weight c ^ M * price T) := by
  have h₁ : 1 ≤ weight c := by
    simpa [weight] using weight_anti hc hu
  exact (price_insert hc hy).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ hm) (price_pos _).le) (weight_pos (gap_pos (hy.new hc))).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
