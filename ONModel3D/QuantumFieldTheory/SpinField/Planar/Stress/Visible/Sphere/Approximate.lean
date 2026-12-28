module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Positive
import Mathlib.Algebra.QuadraticDiscriminant

/-! Approximating a bounded reading by ordinary finite plane Gram
rows, including on null directions. A near maximizer of twice the
reading minus its squared norm gives a single approximant uniform
over all finite test families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

variable {ρ C ε : ℝ} {K : Kernel 2} {F : PlaneWord ρ → ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ]

private def cross (K : Kernel 2) (a : ι → PlaneWord ρ) (w : ι → ℝ)
    (b : κ → PlaneWord ρ) (v : κ → ℝ) :=
  ∑ i, ∑ j, w i * v j * planePair K ρ (a i) (b j)

private def score (K : Kernel 2) (F : PlaneWord ρ → ℝ)
    (a : ι → PlaneWord ρ) (w : ι → ℝ) :=
  2 * (∑ i, w i * F (a i)) - cross K a w a w

private theorem score_add (hs : ∀ a b, planePair K ρ a b = planePair K ρ b a)
    (F : PlaneWord ρ → ℝ) (a : ι → PlaneWord ρ) (w : ι → ℝ)
    (b : κ → PlaneWord ρ) (v : κ → ℝ) (t : ℝ) :
    score K F (Sum.elim b a) (Sum.elim v (fun i => t * w i)) = score K F b v +
      2 * (∑ i, w i * (F (a i) - ∑ j, v j * planePair K ρ (b j) (a i))) * t -
        cross K a w a w * (t*t) := by
  have ht : (∑ j, ∑ i, v j * (t * w i) * planePair K ρ (b j) (a i)) =
      t * cross K a w b v := by
    rw [Finset.sum_comm]
    simp only [cross, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs (b j) (a i)]
    ring
  have hm : (∑ i, ∑ j, t * w i * v j * planePair K ρ (a i) (b j)) =
      t * cross K a w b v := by
    simp only [cross, Finset.mul_sum, mul_assoc]
  have hq : (∑ i, ∑ j, t * w i * (t * w j) * planePair K ρ (a i) (a j)) =
      (t*t) * cross K a w a w := by
    simp only [cross, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he : (∑ i, w i * (F (a i) - ∑ j, v j * planePair K ρ (b j) (a i))) =
      (∑ i, w i * F (a i)) - cross K a w b v := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, cross, mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs (b j) (a i)]
  have hf : (∑ i, t * w i * F (a i)) = t * ∑ i, w i * F (a i) := by
    simp only [mul_assoc, Finset.mul_sum]
  conv_lhs =>
    simp only [score, cross, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
  rw [ht, hm, hq, he, hf, score]
  unfold cross
  ring

theorem approximate_of_gram (hs : ∀ a b, planePair K ρ a b = planePair K ρ b a)
    (hp : ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
      0 ≤ ∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j))
    (hF : ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
      |∑ i, w i * F (a i)| ≤ C * planeNorm K ρ a w)
    (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (b : β → PlaneWord ρ) (v : β → ℝ),
      ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
        |∑ i, w i * (F (a i) - ∑ j, v j * planePair K ρ (b j) (a i))| ≤
          ε * planeNorm K ρ a w := by
  let S : Set ℝ := {s | ∃ (β : Type) (_ : Fintype β) (b : β → PlaneWord ρ) (v : β → ℝ),
    score K F b v = s}
  have hne : S.Nonempty :=
    ⟨_, Empty, inferInstance, Empty.elim, Empty.elim, rfl⟩
  have hsq {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ) :
      planeNorm K ρ a w ^ 2 = cross K a w a w :=
    Real.sq_sqrt (hp a w)
  have hbd : BddAbove S := by
    refine ⟨C^2, ?_⟩
    rintro _ ⟨β,hβ,b,v,rfl⟩
    rw [score, ← hsq]
    nlinarith [(le_abs_self _).trans (hF b v), sq_nonneg (C - planeNorm K ρ b v)]
  obtain ⟨_, ⟨β,hβ,b,v,rfl⟩, hb⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) (sq_pos_of_pos hε))
  refine ⟨β,hβ,b,v,?_⟩
  intro α hα a w
  let D := ∑ i, w i * (F (a i) - ∑ j, v j * planePair K ρ (b j) (a i))
  have hquad (t : ℝ) : 0 ≤ cross K a w a w * (t*t) + (-2*D)*t + ε^2 := by
    have h := le_csSup hbd (show score K F (Sum.elim b a)
        (Sum.elim v (fun i => t * w i)) ∈ S from ⟨β ⊕ α, inferInstance, _, _, rfl⟩)
    rw [score_add hs] at h
    unfold D
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim, ← hsq] at hd
  apply le_of_sq_le_sq _ (mul_nonneg hε.le (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow]
  change D^2 ≤ ε^2 * planeNorm K ρ a w ^ 2
  linarith

open Construction Construction.ContactGrid NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

theorem plane_approximate (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hρ : 0 < ρ)
    (hF : ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
      |∑ i, w i * F (a i)| ≤ C * planeNorm K ρ a w)
    (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (b : β → PlaneWord ρ) (v : β → ℝ),
      ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
        |∑ i, w i * (F (a i) - ∑ j, v j * planePair K ρ (b j) (a i))| ≤
          ε * planeNorm K ρ a w :=
  approximate_of_gram (plane_symm hν hm hρ) (plane_nonneg hν hm hρ) hF hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
