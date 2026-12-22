module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Compare

/-! A nonnegative Gram factorization for the finite radial
covariance. The off-site part is split equally between the two
ordered orientations of each edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]
open Wick

def hit (i j : I) : ℝ := if i = j then 1 else 0

def edge (J : I → I → ℝ) (m : ℕ) (p : I × I) (x : I) : ℝ :=
  Real.sqrt (J p.1 p.2 / (2 * (m:ℝ)^2)) * (hit p.1 x + hit p.2 x)

def leftOver (m : ℕ) (J : I → I → ℝ) (x : I) :=
  (m:ℝ)⁻¹ - (∑ j, J x j) / (m:ℝ)^2

variable {J : I → I → ℝ} {m : ℕ}

theorem edge_sum (hj : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (m : ℕ) (x y : I) :
    ∑ p, edge J m p x * edge J m p y =
      J x y / (m:ℝ)^2 + (if y = x then (∑ j, J x j) / (m:ℝ)^2 else 0) := by
  let F (i j : I) := J i j / (2 * (m:ℝ)^2)
  have he (i j : I) : edge J m (i,j) x * edge J m (i,j) y =
      (F i j * hit i x * hit i y + F i j * hit j x * hit j y) +
        (F i j * hit i x * hit j y + F i j * hit j x * hit i y) := by
    unfold edge
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (div_nonneg (hj i j) (by positivity))]
    unfold F
    ring
  have h₁ : (∑ i, ∑ j, F i j * hit i x * hit i y) =
      if y = x then ∑ j, F x j else 0 := by
    rw [Finset.sum_comm]
    simp only [hit,mul_ite,mul_one,mul_zero]
    by_cases h : y = x <;> simp [h]
  have h₂ : (∑ i, ∑ j, F i j * hit j x * hit j y) =
      if y = x then ∑ j, F x j else 0 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ =>
      by dsimp only [F]; rw [hs j i])).trans h₁
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,h₁,h₂]
  have h₃ : ∀ u v, (∑ i, ∑ j, F i j * hit i u * hit j v) = F u v := by
    intro u v
    simp [hit]
  rw [h₃]
  have h₄ : (∑ i, ∑ j, F i j * hit j x * hit i y) = F y x := by
    simp [hit]
  rw [h₄]
  simp only [F,← Finset.sum_div,hs y x]
  split <;> ring

theorem factors (hm : 0 < m) (hj : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hd : ∀ i, ∑ j, J i j ≤ m) :
    Factors (rates m J) := by
  have hp (i : I) : 0 ≤ leftOver m J i := by
    have ht := hd i
    unfold leftOver
    field_simp
    linarith
  refine ⟨I ⊕ (I × I),inferInstance,
    Sum.elim (fun i x => Real.sqrt (leftOver m J i) * hit i x) (edge J m),?_,?_⟩
  · have hh (i j : I) : 0 ≤ hit i j := by unfold hit; split <;> simp
    rintro (i|p) x
    · exact mul_nonneg (Real.sqrt_nonneg _) (hh _ _)
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hh _ _) (hh _ _))
  intro x y
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,edge_sum hj hs]
  by_cases he : y = x
  · subst y
    simp [hit,← sq,Real.sq_sqrt (hp _),rates]
    unfold leftOver
    ring
  simp [hit,rates,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
