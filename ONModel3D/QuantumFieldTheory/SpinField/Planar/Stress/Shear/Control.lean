module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Orbit

/-! The common perpendicular decomposes each of the six directional
differences into two orthogonal ones. Thus one scalar shear square
controls each polarization, with the magnetic fourth moment unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ h : ℝ} {ι : Type} [Fintype ι]

/-- The color contraction of a single diameter against an arbitrary
finite sum of radial scalar words. -/
def readDirection (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ) (u : Direction) : ℝ :=
  (2 * h) ^ (2 * Δ - 3) / 2 *
    ∑ i : Fin 2, ∑ j, d j * pairing G Δ (diameter hh h1 u i) (b j)

theorem readDirection_sub (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ)
    (u v : Direction) :
    readDirection G Δ hh h1 b d u - readDirection G Δ hh h1 b d v =
      product G Δ (oriented hh h1 u v) (packetWeight Δ h) b d := by
  simp only [product, Fintype.sum_prod_type, Fintype.sum_bool, oriented, packetWeight, direction,
    Bool.false_eq_true, ite_false, ite_true, Int.cast_one, Int.cast_neg,
    mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib]
  simp only [readDirection, ← Finset.mul_sum, mul_assoc, sub_eq_add_neg]

theorem readDirection_orthogonal (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ)
    {u v : Direction} (huv : u.val ⬝ᵥ v.val = 0) :
    |readDirection G Δ hh h1 b d u - readDirection G Δ hh h1 b d v| ≤
      Real.sqrt (2 * shearSquare P Δ h * product G Δ b d b d) := by
  rw [readDirection_sub, ← orthogonal_square hc hm hh h1 u v huv]
  exact Real.abs_le_sqrt (product_sq_le hc _ _ _ _)

theorem readDirection_face (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ)
    (k : Fin 3) (s : Bool) :
    |readDirection G Δ hh h1 b d (faceVector k s) - readDirection G Δ hh h1 b d reference| ≤
      2 * Real.sqrt (2 * shearSquare P Δ h * product G Δ b d b d) := by
  obtain ⟨v, hv, hu, ht⟩ := face_perpendicular k s
  let w : Direction := ⟨v, hv⟩
  have hf := readDirection_orthogonal hc hm hh h1 b d (u := faceVector k s) (v := w) hu
  have he := readDirection_orthogonal hc hm hh h1 b d (u := reference) (v := w) ht
  rw [two_mul]
  refine (abs_sub_le _ (readDirection G Δ hh h1 b d w) _).trans (add_le_add hf ?_)
  rw [abs_sub_comm]
  exact he

/-- All coefficients of the fixed polarization sum to zero, so a common
reference response can be subtracted before absolute values are taken. -/
theorem face_expansion (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ)
    (A : Tensor) (B : ℝ) :
    product G Δ (face hh h1) (coefficient Δ B h A) b d =
      (-(3 * Δ) / (8 * Real.pi * B)) *
        ∑ k, ∑ s, weight A k s *
          (readDirection G Δ hh h1 b d (faceVector k s) -
            readDirection G Δ hh h1 b d reference) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum, zero_mul, sub_zero]
  simp only [product, Fintype.sum_prod_type, coefficient, amplitude, readDirection, diameter_face,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def faceConstant (Δ B : ℝ) (A : Tensor) : ℝ :=
  |-(3 * Δ) / (8 * Real.pi * B)| * (∑ k, ∑ s, |weight A k s|) * 2

theorem face_product_le (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (b : ι → Word) (d : ι → ℝ)
    (A : Tensor) (B : ℝ) :
    |product G Δ (face hh h1) (coefficient Δ B h A) b d| ≤
      faceConstant Δ B A * Real.sqrt (2 * shearSquare P Δ h * product G Δ b d b d) := by
  rw [face_expansion, abs_mul, faceConstant, mul_assoc _ (2 : ℝ),
    mul_assoc |-(3 * Δ) / (8 * Real.pi * B)|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (readDirection_face hc hm hh h1 b d k s) (abs_nonneg _)

theorem profile_le (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (A : Tensor) (B : ℝ) :
    profile G Δ B A A (h ^ 2) ≤ (faceConstant Δ B A ^ 2 * 2) * shearSquare P Δ h := by
  have he := face_product_le hc hm hh h1 (face hh h1) (coefficient Δ B h A) A B
  rw [product_face hc, ← pow_two] at he
  have hp := profile_nonneg hc A B hh h1
  have hu : 0 ≤ 2 * shearSquare P Δ h := by
    rw [← packet_square hm hh h1]
    exact pairing_nonneg hc _ _
  rcases hp.eq_or_lt with hz | hp'
  · rw [← hz, mul_assoc]
    exact mul_nonneg (sq_nonneg _) hu
  apply le_of_mul_le_mul_right _ hp'
  have hw := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hu hp)] at hw
  simpa only [pow_two, mul_assoc] using hw

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
