module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Factorial

/-! Uniform exponential moment bounds in a fixed set of edges, independently
of all other couplings and of the size of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {I E : Type} [Fintype E] {A t : E → ℝ}

def bias (A t : E → ℝ) (e : E) : ℝ := A e * Real.exp (t e)

def count (m : Arrow E → ℕ) (e : E) : ℕ := m (e,true) + m (e,false)

def exponent (t : E → ℝ) (m : Arrow E → ℕ) : ℝ := ∑ e, (count m e : ℝ) * t e

theorem exponent_eq (t : E → ℝ) (m : Arrow E → ℕ) :
    exponent t m = ∑ a, (m a : ℝ) * t a.1 := by
  simp only [exponent,count,Fintype.sum_prod_type,Fintype.sum_bool,Nat.cast_add,add_mul]

theorem weight_bias (A t : E → ℝ) (m : Arrow E → ℕ) :
    weight (rate (bias A t)) m = Real.exp (exponent t m) * weight (rate A) m := by
  rw [weight,weight,exponent_eq,Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  have hr : rate (bias A t) a = Real.exp (t a.1) * rate A a := by
    simp only [rate,bias]
    ring
  rw [hr,mul_pow,Real.exp_natCast_mul,mul_div_assoc]

theorem sector_bias (q : E → Charge I) (A t : E → ℝ) (p : Charge I) (m : Arrow E → ℕ) :
    sector (direction q) (rate (bias A t)) p m =
      Real.exp (exponent t m) * sector (direction q) (rate A) p m := by
  simp only [sector,weight_bias,mul_ite,mul_zero]

theorem weight_bias_le (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (ht : ∀ e, 0 ≤ t e)
    (x : I → Circle) :
    angleWeight q (bias A t) 1 x ≤
      Real.exp (∑ e, A e * (Real.exp (t e) - 1)) * angleWeight q A 1 x := by
  rw [angleWeight,angleWeight,← Real.exp_add,Real.exp_le_exp,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have h : re (q e x * (1:E → Circle) e) ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have hp := mul_le_of_le_one_right
    (mul_nonneg (ha e) (sub_nonneg.mpr (Real.one_le_exp (ht e)))) h
  unfold bias
  linarith only [hp]

variable [Fintype I]

theorem hasSum_exponential (q : E → Charge I) (A t : E → ℝ) :
    HasSum (fun m => Real.exp (exponent t m) * mass q A 1 m)
      (partition q (bias A t) 1 / partition q A 1) := by
  have h := (hasSum_partition q (bias A t)).div_const (partition q A 1)
  simpa only [sector_bias,mul_div_assoc,mass] using h

theorem exponential_bound (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (ht : ∀ e, 0 ≤ t e) :
    (∑' m, Real.exp (exponent t m) * mass q A 1 m) ≤
      Real.exp (∑ e, A e * (Real.exp (t e) - 1)) := by
  rw [(hasSum_exponential q A t).tsum_eq,div_le_iff₀ (partition_pos _ _ _),
    partition,partition,← integral_const_mul]
  have hi (B : E → ℝ) := (continuous_angleWeight q B 1).integrable_of_hasCompactSupport
    (μ := product I) (.of_compactSpace _)
  exact integral_mono (hi _) ((hi A).const_mul _) (weight_bias_le q ha ht)

theorem exponential_local (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (S : Finset E) {r : ℝ} (hr : 0 ≤ r) :
    (∑' m, Real.exp ((∑ e ∈ S, (count m e : ℝ)) * r) * mass q A 1 m) ≤
      Real.exp ((∑ e ∈ S, A e) * (Real.exp r - 1)) := by
  classical
  let t := fun e => if e ∈ S then r else 0
  have ht (e) : 0 ≤ t e := by
    unfold t
    split
    · exact hr
    · exact le_rfl
  have he (m : Arrow E → ℕ) :
      exponent t m = (∑ e ∈ S, (count m e : ℝ)) * r := by
    rw [exponent,Finset.sum_mul,← Finset.sum_subset (Finset.subset_univ S)
      (f := fun e => (count m e : ℝ) * t e) (fun e _ hn => by simp [t,hn])]
    exact Finset.sum_congr rfl fun e h => by simp [t,h]
  have hc : (∑ e, A e * (Real.exp (t e) - 1)) = (∑ e ∈ S, A e) * (Real.exp r - 1) := by
    rw [Finset.sum_mul,← Finset.sum_subset (Finset.subset_univ S)
      (f := fun e => A e * (Real.exp (t e) - 1)) (fun e _ hn => by simp [t,hn])]
    exact Finset.sum_congr rfl fun e h => by simp [t,h]
  simpa only [he,hc] using exponential_bound q ha ht

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
