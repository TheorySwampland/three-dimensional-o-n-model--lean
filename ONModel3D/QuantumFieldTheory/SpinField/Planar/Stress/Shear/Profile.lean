module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Profile
import Mathlib.Algebra.QuadraticDiscriminant

/-! Positivity of the two-width magnetic Gram matrix. All angular
weights are fixed before either width tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B h t : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem product_comm (hc : G.IsConformal (fun _ => Δ))
    (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ) :
    product G Δ a c b d = product G Δ b d a c := by
  rw [product, product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_symm hc, mul_comm (c i)]

theorem product_linear (hc : G.IsConformal (fun _ => Δ))
    (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ) (u : ℝ) :
    product G Δ (Sum.elim a b) (Sum.elim (fun i => u * c i) d)
        (Sum.elim a b) (Sum.elim (fun i => u * c i) d) =
      product G Δ a c a c * (u * u) + 2 * product G Δ a c b d * u + product G Δ b d b d := by
  have he := product_comm hc a c b d
  conv_lhs =>
    rw [product, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  calc
    _ = u * u * product G Δ a c a c + u * product G Δ a c b d +
        (u * product G Δ b d a c + product G Δ b d b d) := by
      simp only [product, Finset.mul_sum]
      congr 2
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by rw [he]; ring

theorem product_sq_le (hc : G.IsConformal (fun _ => Δ))
    (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ) :
    product G Δ a c b d ^ 2 ≤ product G Δ a c a c * product G Δ b d b d := by
  have hq (u : ℝ) : 0 ≤ product G Δ a c a c * (u * u) + 2 * product G Δ a c b d * u +
      product G Δ b d b d := by
    rw [← product_linear hc]
    exact pairing_nonneg hc _ _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

/-- The norm of a fixed packet of width h is read at radial parameter h². -/
theorem profile_nonneg (hc : G.IsConformal (fun _ => Δ)) (A : Tensor) (B : ℝ)
    (hh : 0 < h) (h1 : h < 1) :
    0 ≤ profile G Δ B A A (h ^ 2) := by
  rw [pow_two, ← product_face hc hh h1 hh h1 A A B]
  exact pairing_nonneg hc _ _

theorem profile_logConvex (hc : G.IsConformal (fun _ => Δ)) (A : Tensor) (B : ℝ)
    (hh : 0 < h) (h1 : h < 1) (ht : 0 < t) (t1 : t < 1) :
    profile G Δ B A A (t * h) ^ 2 ≤
      profile G Δ B A A (h ^ 2) * profile G Δ B A A (t ^ 2) := by
  rw [pow_two h, pow_two t, ← product_face hc hh h1 ht t1 A A B,
    ← product_face hc hh h1 hh h1 A A B, ← product_face hc ht t1 ht t1 A A B]
  exact product_sq_le hc _ _ _ _

/-- Cauchy–Schwarz for the difference of two packet widths, with no
restriction on their ratio. -/
theorem response_sub_sq_le (hc : G.IsConformal (fun _ => Δ))
    (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ) (w : Word) :
    (response G Δ a c w - response G Δ b d w) ^ 2 ≤
      (product G Δ a c a c + product G Δ b d b d - 2 * product G Δ a c b d) *
        pairing G Δ w w := by
  have hu := response_sq_le hc (Sum.elim a b) (Sum.elim (fun i => -1 * c i) d) w
  rw [product_linear hc] at hu
  have he : response G Δ (Sum.elim a b) (Sum.elim (fun i => -1 * c i) d) w =
      -(response G Δ a c w - response G Δ b d w) := by
    simp [response, Fintype.sum_sum_type, sub_eq_add_neg, add_comm]
  rw [he, neg_sq] at hu
  exact hu.trans_eq (by ring)

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
