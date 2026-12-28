module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Quadratic

/-! Control the square of the sum over a magnetic band by the mass of
a positive magnetic word on the full doubled configuration space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ} {Y : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ} {b : Spacing}
    {g : Fin n → RealTest}

theorem append_compact (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    ∀ i, HasCompactSupport ⇑(Fin.append g g i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hg j
  · rw [Fin.append_right]
    exact hg j

theorem magneticWeight_nonneg (hg : ∀ i x, 0 ≤ g i x) (v : Config 2 n) :
    0 ≤ magneticWeight g v :=
  Finset.prod_nonneg fun i _ => hg i (v i)

/-- Nonnegative comparison density for the two copies. -/
def squareWeight (b : Spacing) (r : ℕ) (g : Fin n → RealTest) (x : Fin (n+n) → Site) : ℝ :=
  b.val ^ (3*(n+n)) *
    ((1 - pairMask (n+n) r (position b ∘ x)) * magneticWeight (Fin.append g g) (position b ∘ x))

theorem squareWeight_nonneg (b : Spacing) (r : ℕ) (hg : ∀ i x, 0 ≤ g i x)
    (x : Fin (n+n) → Site) : 0 ≤ squareWeight b r g x := by
  rw [squareWeight, magneticWeight_append]
  exact mul_nonneg (pow_nonneg b.property.le _)
    (mul_nonneg (sub_nonneg.mpr (pairMask_mem_Icc _ _ _).2)
      (mul_nonneg (magneticWeight_nonneg hg _) (magneticWeight_nonneg hg _)))

theorem square_coefficient_bound (r : ℕ) (hg : ∀ i x, 0 ≤ g i x)
    (hq : ∀ y ∈ Y, |q y| ≤ b.val ^ (3*n) *
      ((1 - pairMask n r (position b ∘ y)) * magneticWeight g (position b ∘ y)))
    {u v : Fin n → Site} (hu : u ∈ Y) (hv : v ∈ Y) :
    |q u| * |q v| ≤ squareWeight b r g (Fin.append u v) := by
  have h₁ : |q u| ≤ b.val ^ (3*n) * magneticWeight g (position b ∘ u) :=
    (hq u hu).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (magneticWeight_nonneg hg _)
        (sub_le_self _ (pairMask_mem_Icc _ _ _).1)) (pow_nonneg b.property.le _))
  have hm : pairMask (n+n) r (position b ∘ Fin.append u v) ≤ pairMask n r (position b ∘ v) := by
    simpa only [Function.comp_def, Fin.append_right] using
      pairMask_append_right r (position b ∘ Fin.append u v)
  have h₂ : |q v| ≤ b.val ^ (3*n) *
      ((1 - pairMask (n+n) r (position b ∘ Fin.append u v)) * magneticWeight g (position b ∘ v)) :=
    (hq v hv).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hm _) (magneticWeight_nonneg hg _))
      (pow_nonneg b.property.le _))
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq ?_
  rw [squareWeight, magneticWeight_append, Nat.mul_add, pow_add]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]
  ring

theorem polynomial_square_le (hν : HasPositiveSpinMoments ν) (z : Spacing → Spacing)
    (l : Fin n → Fin 2) (r : ℕ) (hc : ∀ i, HasCompactSupport ⇑(g i))
    (hg : ∀ i x, 0 ≤ g i x)
    (hq : ∀ y ∈ Y, |q y| ≤ b.val ^ (3*n) *
      ((1 - pairMask n r (position b ∘ y)) * magneticWeight g (position b ∘ y))) :
    (∫ σ, polynomial z b l Y (fun y => |q y|) σ ^ 2 ∂ν.toMeasure) ≤
      spinGrid ν z b (Fin.append l l) (Fin.append g g) (fun v => 1 - pairMask (n+n) r v) := by
  classical
  let H (x : Fin (n+n) → Site) :=
    squareWeight b r g x * spinKernel ν z b (Fin.append l l) x
  have hs : Summable H := by
    have ht := summable_weight b ((compact_magneticWeight (append_compact hc)).mul_left
      (f := fun v => 1 - pairMask (n+n) r v)) (spinKernel ν z b (Fin.append l l))
    simpa only [H, squareWeight, Pi.mul_apply, mul_assoc] using ht
  have ht (x) : 0 ≤ H x :=
    mul_nonneg (squareWeight_nonneg b r hg x) (spinKernel_nonneg hν z b _ _)
  let e := Fin.appendEquiv (α := Site) n n
  calc
    _ ≤ ∑ x ∈ (Y ×ˢ Y).image e, H x := by
      rw [polynomial_square, Finset.sum_image e.injective.injOn, Finset.sum_product]
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      exact mul_le_mul_of_nonneg_right (square_coefficient_bound r hg hq hu hv)
        (spinKernel_nonneg hν z b _ _)
    _ ≤ ∑' x, H x := hs.sum_le_tsum _ fun x _ => ht x
    _ = _ := by simp only [H, squareWeight, spinGrid, gridSum, mul_assoc]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
