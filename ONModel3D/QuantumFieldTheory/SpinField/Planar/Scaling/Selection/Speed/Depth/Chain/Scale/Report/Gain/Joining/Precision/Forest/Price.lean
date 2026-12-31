module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Geometry

/-! Collect the fixed branch charges and the simultaneous
scale-gap volume before applying the single-chain estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram Network.Diagram.Forest
open Finset (univ mem_univ)
open Real (exp)
open scoped Classical

variable {s : Shape} {A B L C ρ ε : ℝ} {x : Data s}

def weight (C ρ : ℝ) (i : Branch s) := C * ρ ^ length i

def factor (A B C ρ : ℝ) (x : Data s) (i : Branch s) :=
  ∏ j ∈ subtree A B x univ i, weight C ρ j

def price (A B L C ρ ε : ℝ) (x : Data s) (i : Branch s) :=
  factor A B C ρ x i * exp (ε * charge A B L x i)

def budget (A B L C ρ ε : ℝ) (x : Data s) (i : Branch s) :=
  (∏ j ∈ children A B x univ (some i), factor A B C ρ x j) * exp (ε * charge A B L x i)

theorem factor_nonneg (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (i : Branch s) :
    0 ≤ factor A B C ρ x i :=
  Finset.prod_nonneg fun _ _ => mul_nonneg hC (pow_nonneg hρ _)

theorem price_eq (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (i : Branch s) :
    C * ρ ^ length i * budget A B L C ρ ε x i = price A B L C ρ ε x i := by
  rw [budget,price,← mul_assoc]
  congr 1
  apply Additive.ofMul.injective
  simpa only [factor,weight,ofMul_mul,ofMul_prod] using
    sum_subtree h hA hB (D := univ) (mem_univ i) (fun j => Additive.ofMul (weight C ρ j))

theorem prices (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    {J : Finset (Branch s)} {v : ℝ} (hv : ∑ i ∈ J, charge A B L x i ≤ v) :
    (∏ i ∈ J, price A B L C ρ ε x i) ≤ (∏ i ∈ J, factor A B C ρ x i) * exp (ε * v) := by
  unfold price
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hε))
    (Finset.prod_nonneg fun i _ => factor_nonneg hC hρ i)

theorem roots_price (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    {v : ℝ} (hv : ∑ i ∈ roots A B x univ, charge A B L x i ≤ v) :
    (∏ i ∈ roots A B x univ, price A B L C ρ ε x i) ≤
      C ^ endpoints s * ρ ^ marks s * exp (ε * v) := by
  refine (prices hC hρ hε hv).trans_eq ?_
  have he : (∏ i ∈ roots A B x univ, factor A B C ρ x i) = ∏ i : Branch s, weight C ρ i := by
    apply Additive.ofMul.injective
    simpa only [factor,ofMul_prod] using
      sum_roots_subtree h hA hB univ (fun j => Additive.ofMul (weight C ρ j))
  rw [he]
  simp only [weight,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum,
    Finset.card_univ,card_branch,sum_length]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
