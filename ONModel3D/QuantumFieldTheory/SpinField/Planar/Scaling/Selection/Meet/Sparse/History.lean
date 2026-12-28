module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Marginal
import Mathlib.Tactic.Push

/-! The two local-kernel histories have an exact logarithmic sum on
the common set selected under the true path laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

/-- Full path probabilities and the sequence of retained local histories.
Conditional probabilities on unobserved histories may use any normalized
version. -/
structure History where
  law : Pair
  length : ℕ
  step : ℕ → Transition law
  left : ℕ → law.Ω → ℝ
  right : ℕ → law.Ω → ℝ
  l_nonneg : ∀ i < length, ∀ x ∈ law.atoms, 0 ≤ left i x
  r_nonneg : ∀ i < length, ∀ x ∈ law.atoms, 0 ≤ right i x
  l_path : law.p = path left length
  r_path : law.q = path right length

namespace History

variable (H : History) {τ : ℝ} {x : H.law.Ω}

def p (x : H.law.Ω) := path (fun i => (H.step i).left) H.length x
def q (x : H.law.Ω) := path (fun i => (H.step i).right) H.length x
def total (x : H.law.Ω) := ∑ i ∈ range H.length, (H.step i).increment x
def good (τ : ℝ) := H.law.atoms.filter fun x => ∀ i < H.length, (H.step i).good τ x

theorem subset (τ : ℝ) : H.good τ ⊆ H.law.atoms := filter_subset _ _

theorem log_sum (hx : x ∈ H.good τ) :
    0 < H.p x ∧ 0 < H.q x ∧ log (H.p x / H.q x) = H.total x ∧
      |H.total x| ≤ H.length * (2 * τ) := by
  obtain ⟨hm, hs⟩ := mem_filter.mp hx
  have ht (i : ℕ) (hi : i ∈ range H.length) :=
    (H.step i).log_increment hm (hs i (mem_range.mp hi))
  refine ⟨prod_pos fun i hi => (ht i hi).1, prod_pos fun i hi => (ht i hi).2.1, ?_, ?_⟩
  · unfold p q path
    rw [← prod_div_distrib, Real.log_prod]
    · exact sum_congr rfl fun i hi => (ht i hi).2.2.1
    exact fun i hi => (div_pos (ht i hi).1 (ht i hi).2.1).ne'
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
    (ht i hi).2.2.2).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))

/-- A union over the polynomial number of reports, never over the
exponential number of histories. -/
theorem bad_mass {b : ℝ}
    (h : ∀ i < H.length, (H.step i).joint.data.mass τ ≤ b ∧
      (H.step i).prior.data.mass τ ≤ b) :
    ∑ x ∈ H.law.atoms \ H.good τ, (H.law.p x + H.law.q x) ≤ H.length * (2 * b) := by
  let W (x : H.law.Ω) := H.law.p x + H.law.q x
  let F (x : H.law.Ω) := ∑ i ∈ range H.length, (H.step i).cost τ x
  have hn (x : H.law.Ω) (hx : x ∈ H.law.atoms) : 0 ≤ W x :=
    add_nonneg (H.law.left x hx) (H.law.right x hx)
  have he (x : H.law.Ω) (hx : x ∈ H.law.atoms \ H.good τ) : 1 ≤ F x := by
    obtain ⟨hu, hv⟩ := mem_sdiff.mp hx
    have hf : ¬ ∀ i < H.length, (H.step i).good τ x :=
      fun he => hv (mem_filter.mpr ⟨hu, he⟩)
    push Not at hf
    obtain ⟨i, hi, hi'⟩ := hf
    exact ((H.step i).charge hi').trans
      (single_le_sum (f := fun j => (H.step j).cost τ x)
        (fun j _ => (H.step j).cost_nonneg _ _) (mem_range.mpr hi))
  calc
    _ ≤ ∑ x ∈ H.law.atoms \ H.good τ, W x * F x :=
      sum_le_sum fun x hx => le_mul_of_one_le_right (hn x (mem_sdiff.mp hx).1) (he x hx)
    _ ≤ ∑ x ∈ H.law.atoms, W x * F x := sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun x hx _ => mul_nonneg (hn x hx) (sum_nonneg fun i _ => (H.step i).cost_nonneg _ _)
    _ ≤ ∑ _i ∈ range H.length, 2*b := by
      simp only [W, F, mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      simp only [Transition.cost, mul_add, sum_add_distrib, Marginal.rejected_mass]
      obtain ⟨h₁, h₂⟩ := h i (mem_range.mp hi)
      exact (add_le_add h₁ h₂).trans_eq (two_mul _).symm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
