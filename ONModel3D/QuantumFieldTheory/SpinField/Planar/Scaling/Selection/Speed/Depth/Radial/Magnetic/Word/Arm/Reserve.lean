module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost

/-! Attach a fraction of the uniform bound to the weak norm at each
vertex. The exponent counts precisely the marks below that vertex,
so fractions for different children multiply without further loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Network.Diagram Network.Diagram.Forest
open Finset

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {v w : Branch s → ℝ}

def weight (A B : ℝ) (x : Data s) (θ : ℝ) (i : Branch s) :=
  θ ^ (∑ j ∈ subtree A B x univ i, Forest.length j)

def charge (A B : ℝ) (x : Data s) (θ : ℝ) (v w : Branch s → ℝ) (i : Branch s) :=
  max (v i) (weight A B x θ i * w i)

theorem weight_top (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (θ : ℝ) :
    ∏ i ∈ roots A B x univ, weight A B x θ i = θ ^ marks s := by
  simp only [weight,prod_pow_eq_pow_sum,sum_roots_subtree h hA hB,sum_length]

theorem weight_step (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (θ : ℝ) (i : Branch s) :
    θ ^ Forest.length i * ∏ j ∈ children A B x univ (some i), weight A B x θ j =
      weight A B x θ i := by
  simp only [weight,prod_pow_eq_pow_sum,← pow_add,sum_subtree h hA hB (mem_univ i)]

theorem weight_ge (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (A B : ℝ) (x : Data s) (i : Branch s) :
    θ ^ marks s ≤ weight A B x θ i := by
  apply pow_le_pow_of_le_one hθ hθ'
  rw [← sum_length]
  exact sum_le_sum_of_subset (subset_univ _)

theorem charge_nonneg (hv : ∀ i, 0 ≤ v i) (A B : ℝ) (x : Data s)
    (θ : ℝ) (w : Branch s → ℝ) (i : Branch s) :
    0 ≤ charge A B x θ v w i := (hv i).trans (le_max_left _ _)

theorem charge_weak (hv : ∀ i, 0 ≤ v i) (A B : ℝ) (x : Data s)
    (θ : ℝ) (w : Branch s → ℝ) (K : Finset (Branch s)) :
    ∏ j ∈ K, v j ≤ ∏ j ∈ K, charge A B x θ v w j :=
  prod_le_prod₀ (fun j _ => hv j) (fun _ _ => le_max_left _ _)

theorem charge_strong (hθ : 0 ≤ θ) (hw : ∀ i, 0 ≤ w i) (A B : ℝ) (x : Data s)
    (v : Branch s → ℝ) (K : Finset (Branch s)) :
    (∏ j ∈ K, weight A B x θ j) * (∏ j ∈ K, w j) ≤
      ∏ j ∈ K, charge A B x θ v w j := by
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg hθ _) (hw j)) (fun _ _ => le_max_right _ _)

theorem charge_at (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hθ : 0 ≤ θ) (hw : ∀ i, 0 ≤ w i) (v : Branch s → ℝ) (i : Branch s) :
    weight A B x θ i * (∏ j ∈ children A B x univ (some i), w j) ≤
    θ ^ Forest.length i * ∏ j ∈ children A B x univ (some i), charge A B x θ v w j := by
  rw [← weight_step h hA hB θ i,mul_assoc]
  exact mul_le_mul_of_nonneg_left (charge_strong hθ hw A B x v _) (pow_nonneg hθ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
