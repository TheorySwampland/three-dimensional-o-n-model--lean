module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement

/-! A finite product adds the rates and the polynomial degrees.
Summing the path errors at that rate adds one more polynomial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def pathRate (m : ℕ) (γ : ℝ) (N t : ℕ) : ℝ :=
  (t+1:ℝ)^N*((width m:ℝ)^(-γ))^t

theorem pathRate_nonneg (m : ℕ) (γ : ℝ) (N t : ℕ) :
    0 ≤ pathRate m γ N t :=
  mul_nonneg (pow_nonneg (by positivity) _)
    (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

theorem pathRate_prod (m : ℕ) {q : ℕ} (γ : Fin q → ℝ) (N : Fin q → ℕ) (t : ℕ) :
    ∏ i, pathRate m (γ i) (N i) t = pathRate m (∑ i, γ i) (∑ i, N i) t := by
  have hbase : (∏ i, (width m:ℝ)^(-γ i)) = (width m:ℝ)^(-(∑ i, γ i)) := by
    rw [← sum_neg_distrib,Real.rpow_sum_of_pos (Nat.cast_pos.mpr (width_pos m))]
  simp only [pathRate,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow,hbase]

private theorem pathRate_step_le {m N t n : ℕ} {γ W : ℝ}
    (hγ : γ ≤ W) (ht : t ≤ n) :
    pathRate m γ N t*((width m:ℝ)^(-W))^(n-t) ≤ pathRate m γ N n := by
  let b := (width m:ℝ)
  have hb : 1 ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have hb₀ := zero_le_one.trans hb
  have hs : b^(-W) ≤ b^(-γ) := Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hγ)
  have hpoly : (t+1:ℝ)^N ≤ (n+1:ℝ)^N :=
    pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr ht) le_rfl) _
  have hrate : (b^(-γ))^t*(b^(-W))^(n-t) ≤ (b^(-γ))^n := calc
    _ ≤ (b^(-γ))^t*(b^(-γ))^(n-t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hb₀ _) hs _)
        (pow_nonneg (Real.rpow_nonneg hb₀ _) _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le ht]
  calc
    _ = (t+1:ℝ)^N*((b^(-γ))^t*(b^(-W))^(n-t)) := by rw [pathRate,mul_assoc]
    _ ≤ _ := mul_le_mul hpoly hrate
      (mul_nonneg (pow_nonneg (Real.rpow_nonneg hb₀ _) _) (pow_nonneg (Real.rpow_nonneg hb₀ _) _))
      (pow_nonneg (by positivity) _)

theorem pathRate_telescope {m N : ℕ} {γ W C : ℝ} (_hm : 1 ≤ m) (hγ : γ ≤ W)
    (hC : 0 ≤ C) (f : ℕ → ℝ) (n : ℕ)
    (he : ∀ t < n, |f (t+1)-f t| ≤ C*pathRate m γ N t*((width m:ℝ)^(-W))^(n-t))
    (hz : |f n| ≤ C*pathRate m γ N n) :
    |f 0| ≤ C*pathRate m γ (N+1) n := by
  have hsum : f 0 = f n-∑ t ∈ range n, (f (t+1)-f t) := by
    rw [sum_range_sub]
    ring
  have hs (t : ℕ) (ht : t ∈ range n) :
      |f (t+1)-f t| ≤ C*pathRate m γ N n := calc
    _ ≤ C*pathRate m γ N t*((width m:ℝ)^(-W))^(n-t) := he t (mem_range.mp ht)
    _ = C*(pathRate m γ N t*((width m:ℝ)^(-W))^(n-t)) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (pathRate_step_le hγ (mem_range.mp ht).le) hC
  calc
    _ = |f n-∑ t ∈ range n, (f (t+1)-f t)| := congrArg abs hsum
    _ ≤ |f n| + |∑ t ∈ range n, (f (t+1)-f t)| := by
      rw [sub_eq_add_neg,← abs_neg (∑ t ∈ range n, (f (t+1)-f t))]
      exact abs_add_le _ _
    _ ≤ C*pathRate m γ N n + ∑ t ∈ range n, C*pathRate m γ N n :=
      add_le_add hz ((abs_sum_le_sum_abs ..).trans (sum_le_sum hs))
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pathRate,pathRate,pow_succ (n+1:ℝ) N]
      ring

theorem pathRate_product_bound (m : ℕ) {q : ℕ} (γ : Fin q → ℝ) (N : Fin q → ℕ)
    (t : ℕ) {A : ℝ} (hA : 0 ≤ A) {B X : Fin q → ℝ}
    (hX : ∀ i, 0 ≤ X i) (h : ∀ i, X i ≤ pathRate m (γ i) (N i) t * B i) :
    A*(∏ i, X i) ≤ (A*(∏ i, B i))*pathRate m (∑ i, γ i) (∑ i, N i) t := calc
  _ ≤ A*(∏ i, pathRate m (γ i) (N i) t * B i) :=
    mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => hX i) (fun i _ => h i)) hA
  _ = _ := by rw [prod_mul_distrib,pathRate_prod]; ring

theorem pathRate_product_telescope {m q : ℕ} (hm : 1 ≤ m) (γ : Fin q → ℝ) (N : Fin q → ℕ)
    {W A : ℝ} (hγ : (∑ i, γ i) ≤ W) (hA : 0 ≤ A) {B : Fin q → ℝ}
    (hB : ∀ i, 0 ≤ B i) {X : ℕ → Fin q → ℝ} (f : ℕ → ℝ) (n : ℕ)
    (hX : ∀ t ≤ n, ∀ i, 0 ≤ X t i)
    (h : ∀ t ≤ n, ∀ i, X t i ≤ pathRate m (γ i) (N i) t * B i)
    (he : ∀ t < n, |f (t+1)-f t| ≤ (A*(∏ i, X t i))*((width m:ℝ)^(-W))^(n-t))
    (hz : |f n| ≤ A*(∏ i, X n i)) :
    |f 0| ≤ (A*(∏ i, B i))*pathRate m (∑ i, γ i) ((∑ i, N i)+1) n := by
  refine pathRate_telescope hm hγ (mul_nonneg hA (prod_nonneg fun i _ => hB i)) f n ?_ ?_
  · intro t ht
    exact (he t ht).trans (mul_le_mul_of_nonneg_right
      (pathRate_product_bound m γ N t hA (hX t ht.le) (h t ht.le))
      (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _))
  · exact hz.trans (pathRate_product_bound m γ N n hA (hX n le_rfl) (h n le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
