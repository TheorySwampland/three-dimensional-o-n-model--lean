module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Factor
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Neumann expansion of the radial covariance in the original
interaction units. Its entries are m⁻¹ times the identity plus
m⁻² times the dressed interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def dressed (J : I → I → ℝ) (m : ℕ) (i j : I) :=
  ∑' k : ℕ, ((m:ℝ)⁻¹)^k * ((Matrix.of J)^(k+1)) i j

def shifted (J : I → I → ℝ) (h : I → ℂ) (m : ℕ) (i : I) :=
  h i + ∑ j, (m:ℂ)⁻¹ * ((dressed J m i j:ℂ) * h j)

variable {J : I → I → ℝ} (hj : ∀ i j, 0 ≤ J i j)

include hj in
theorem entry_nonneg (k : ℕ) (i j : I) : 0 ≤ ((Matrix.of J)^(k+1)) i j := by
  induction k generalizing j with
  | zero => simpa using hj i j
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (ih s) (hj s j)

include hj in
theorem dressed_nonneg (m : ℕ) (i j : I) : 0 ≤ dressed J m i j :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (entry_nonneg hj k i j)

theorem dressed_symmetric (hs : ∀ i j, J i j = J j i) (m : ℕ) (i j : I) :
    dressed J m i j = dressed J m j i := by
  have ha : (Matrix.of J).IsSymm := Matrix.ext (fun x y => hs _ _)
  exact tsum_congr fun k => congrArg (_ * ·) ((ha.pow (k+1)).apply j i)

include hj in
theorem entry_bound {B : ℝ} (hb : 0 < B) (hr : ∀ i, ∑ j, J i j ≤ B)
    (k : ℕ) (i j : I) : ((Matrix.of J)^(k+1)) i j ≤ B^(k+1) := by
  induction k generalizing i with
  | zero =>
    rw [zero_add,pow_one,pow_one,Matrix.of_apply]
    exact (Finset.single_le_sum (f := J i) (fun _ _ => hj i _) (Finset.mem_univ j)).trans (hr i)
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih x) (hj i x))).trans ?_
    rw [← Finset.sum_mul,pow_succ' B (k+1)]
    exact mul_le_mul_of_nonneg_right (hr i) (by positivity)

include hj in
theorem dressed_limit : Tendsto (dressed J) atTop (𝓝 J) := by
  let B := 1 + ∑ i, ∑ j, J i j
  have hb : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hj i j)))
  have hr (i : I) : ∑ j, J i j ≤ B :=
    (Finset.single_le_sum (f := fun x => ∑ j, J x j)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hj _ _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : ∑' k : ℕ, (0:ℝ)^k * (Matrix.of J ^ (k+1)) i j = J i j := by
    rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk,zero_mul])]
    simp
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right B)
    (fun k => (ht.pow k).mul_const _) ?_
  filter_upwards [(ht.mul_const B).eventually
    (ge_mem_nhds (by simp : (0:ℝ)*B < 1/2))] with m hm k
  have hn := entry_nonneg hj k i j
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hn)]
  refine (mul_le_mul_of_nonneg_left (entry_bound hj hb hr k i j) (by positivity)).trans ?_
  rw [pow_succ,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) hb.le

include hj in
theorem shifted_limit (h : I → ℂ) : Tendsto (shifted J h) atTop (𝓝 h) := by
  have ht : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) from
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_pi_nhds.mpr fun i => ?_
  have he (j : I) := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (dressed_limit hj) i) j)).mul_const (h j)
  simpa only [shifted,zero_mul,Finset.sum_const_zero,add_zero,Function.comp_def] using
    (tendsto_finsetSum Finset.univ fun j _ => ht.mul (he j)).const_add (h i)

include hj in
theorem eventual_factors (hs : ∀ i j, J i j = J j i) :
    ∀ᶠ m : ℕ in atTop, Wick.Factors (rates m (dressed J m)) := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i, ∑ j, dressed J m i j ≤ (m:ℝ) := by
    refine eventually_all.mpr fun i => ?_
    have hu := tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (dressed_limit hj) i) j
    filter_upwards [hu.eventually (ge_mem_nhds (lt_add_one _)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ((∑ j, J i j)+1))] with m h₁ h₂
    exact h₁.trans h₂
  filter_upwards [h,eventually_gt_atTop 0] with m hm hp
  exact factors hp (dressed_nonneg hj _) (dressed_symmetric hs _) hm

def values (J : I → I → ℝ) (h : I → ℂ) (m : ℕ) (n : I → ℕ) :=
  sum (dressed J m) (shifted J h m) (seed m n)

include hj in
theorem values_limit {α : Type} {l : Filter α} (h : I → ℂ) {m : α → ℕ} {n : α → I → ℕ}
    {r : I → ℝ} (hm : Tendsto m l atTop) (hn : ∀ᶠ u in l, below (m u) (n u))
    (hr : ∀ i, Tendsto (fun u => (n u i:ℝ) / m u) l (𝓝 (r i))) (p q : I → ℕ) :
    Tendsto (fun u => values J h (m u) (n u) p q) l (𝓝 (sum J h (circle r) p q)) :=
  clone_limit ((dressed_limit hj).comp hm) ((shifted_limit hj h).comp hm) hm hn hr p q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
