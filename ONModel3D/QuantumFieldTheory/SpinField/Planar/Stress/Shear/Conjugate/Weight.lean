module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Map

/-! Scalar weights of a ball automorphism. The weights at reflected
points cancel the change of radial normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

def weight (Δ : ℝ) (j : Fin 3) (t : ℝ) (u : Point 2) : ℝ :=
  (stretch t / den j t u) ^ Δ

def jac (Δ : ℝ) (j : Fin 3) (t : ℝ) (x : Config 2 n) : ℝ :=
  ∏ k, weight Δ j t (x k)

theorem weight_pos (ht : 0 < stretch t) (hu : radius u < 1) (Δ : ℝ) (j : Fin 3) :
    0 < weight Δ j t u :=
  Real.rpow_pos_of_pos (div_pos ht (den_pos ht hu j)) _

theorem jac_pos (ht : 0 < stretch t) (hx : Good x) (Δ : ℝ) (j : Fin 3) :
    0 < jac Δ j t x := Finset.prod_pos fun k _ => weight_pos ht (hx.2.2 k) Δ j

theorem den_outer (hu : u ≠ 0) (ha : u ≠ t • axis j) :
    0 < den j t (inversion u) := by
  rw [WardFlux.Chart.den_inversion hu]
  exact div_pos (sq_pos_of_pos (radius_pos (sub_ne_zero.mpr ha))) (sq_pos_of_pos (radius_pos hu))

theorem weight_outer (ht : 0 < stretch t) (hu : u ≠ 0) (hr : radius u < 1)
    (ha : u ≠ t • axis j) (Δ : ℝ) :
    weight Δ j t (inversion u) * radius (shift j t u) ^ (2 * Δ) =
      weight Δ j t u * radius u ^ (2 * Δ) := by
  have hd := den_pos ht hr j
  have hp := den_outer hu ha
  rw [weight, weight, ← WardFlux.Chart.power_sq, ← WardFlux.Chart.power_sq,
    ← Real.mul_rpow (div_pos ht hp).le (sq_nonneg _),
    ← Real.mul_rpow (div_pos ht hd).le (sq_nonneg _), shift_sq hd,
    WardFlux.Chart.den_inversion hu]
  have h₁ := radius_pos hu
  have h₂ := radius_pos (sub_ne_zero.mpr ha)
  congr 1
  field_simp

theorem jac_outer (ht : 0 < stretch t) (hx : Good x) (ha : Avoids j t x) (Δ : ℝ) :
    jac Δ j t (inversion ∘ x) * size Δ (shift j t ∘ x) =
      jac Δ j t x * size Δ x := by
  simp only [jac, size, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => weight_outer ht (hx.2.1 k) (hx.2.2 k) (ha k) Δ

theorem jac_append (Δ : ℝ) (j : Fin 3) (t : ℝ) (x : Config 2 n) (y : Config 2 m) :
    jac Δ j t (Fin.append x y) = jac Δ j t x * jac Δ j t y := by
  simp [jac, Fin.prod_univ_add]

theorem jac_cancel (ht : 0 < stretch t) (hd : ∀ k, 0 < den j t (x k)) (Δ : ℝ) :
    jac Δ j t x * (∏ k, den j t (x k) ^ Δ) = energy Δ n (stretch t) := by
  rw [jac, ← Finset.prod_mul_distrib]
  have he (k : Fin n) : weight Δ j t (x k) * den j t (x k) ^ Δ = stretch t ^ Δ := by
    rw [weight, Real.div_rpow ht.le (hd k).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hd k) Δ).ne']
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, energy]

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
