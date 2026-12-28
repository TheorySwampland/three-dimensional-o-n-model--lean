module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Continuum

/-!
# Reading a split word against general test coefficients

Only the coefficients are changed when a magnetic test is evaluated at
the center. All the magnetic sites in the kernel retain their positions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

abbrev Coeff (n : ℕ) := (Fin n → Fin 2) → Fin 3 × Fin 3 → Config 2 (n+1) → ℝ

def term (K : Kernel 2) (t : Spacing) (w : Coeff n) (l : Fin n → Fin 2)
    (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) (Y : Config 2 (n+1)) : ℝ :=
  w l b Y * K (n+2) (Fin.cons i (Fin.cons i l))
    (Insertion.pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s) (Y 0, Fin.tail Y))

def reading (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (w : Coeff n) (Y : Config 2 (n+1)) : ℝ :=
  ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
    ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
      ∑ j, ∑ s, weight (Insertion.pair b) j s * ∑ i, term K t w l b j s i Y

theorem reading_mul (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (w : Coeff n)
    (m : Config 2 (n+1) → ℝ) (Y : Config 2 (n+1)) :
    reading K Δ B t (fun l b => m * w l b) Y = m Y * reading K Δ B t w Y := by
  simp only [reading, term, Pi.mul_apply, mul_assoc, ← Finset.mul_sum]
  simp only [mul_left_comm (m Y), Finset.mul_sum]

theorem reading_sub (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (w w' : Coeff n)
    (Y : Config 2 (n+1)) :
    reading K Δ B t (w - w') Y = reading K Δ B t w Y - reading K Δ B t w' Y := by
  simp only [reading, term, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem reading_test (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (f : Fin n → SpinTest 2)
    (hA : IsWindow A) (Y : Config 2 (n+1)) :
    reading K Δ B t (testWeight f A (fun _ => 1)) Y =
      magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y) := by
  simpa only [one_mul, Fin.cons_self_tail] using!
    (magneticSplitDensity_eq_sum K Δ B t f hA (fun _ => 1) (Y 0, Fin.tail Y)).symm

theorem integral_reading (Δ B : ℝ) (t : Spacing) (w : Coeff n)
    (hi : ∀ l b j s i, Integrable (term K t w l b j s i)) :
    Integrable (reading K Δ B t w) ∧
    (∫ Y, reading K Δ B t w Y) =
      ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j, ∑ s, weight (Insertion.pair b) j s * ∑ i, ∫ Y, term K t w l b j s i Y := by
  let C := (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2)
  let V := fun l b j s (Y : Config 2 (n+1)) =>
    weight (Insertion.pair b) j s * ∑ i, term K t w l b j s i Y
  let F := fun l b (Y : Config 2 (n+1)) => C * ∑ j, ∑ s, V l b j s Y
  have hv (l b j s) : Integrable (V l b j s) :=
    (integrable_finsetSum _ fun i _ => hi l b j s i).const_mul _
  have hj (l b j) : Integrable (fun Y => ∑ s, V l b j s Y) :=
    integrable_finsetSum _ fun s _ => hv l b j s
  have hF (l b) : Integrable (F l b) :=
    (integrable_finsetSum _ fun j _ => hj l b j).const_mul _
  have hL (l) : Integrable (fun Y => ∑ b, F l b Y) := integrable_finsetSum _ fun b _ => hF l b
  refine ⟨integrable_finsetSum _ fun l _ => hL l, ?_⟩
  change (∫ Y, ∑ l, ∑ b, F l b Y) = _
  rw [integral_finsetSum _ (fun l _ => hL l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun b _ => hF l b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold F
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hj l b j)]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_finsetSum _ (fun s _ => hv l b j s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold V
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi l b j s i)]

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
