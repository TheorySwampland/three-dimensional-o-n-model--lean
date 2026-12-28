module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Change of base for a conditioned, separately calibrated leg. Work in
units of the original marginal and the original two-point reference.
Multiplication identities suffice, so no version of a conditional law on
null atoms, no analytic square root and no summability are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open PowerSeries

variable {R : Type*} [CommRing R] {N : RingSeminorm R} {m : ℕ} {r δ B : ℝ}

theorem cancel_near_one {d : R} (hd : N (1 - d) ≤ 1/2) (v : R) :
    N v ≤ 2 * N (d * v) := by
  have hi : N v ≤ N (d*v) + 1/2 * N v := by
    calc
      _ = N (d*v + (1-d)*v) := by rw [sub_mul, one_mul, add_sub_cancel]
      _ ≤ _ := (map_add_le_add N _ _).trans (add_le_add le_rfl
        ((map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_right hd (apply_nonneg _ _))))
  linarith only [hi]

/-- Cancellation by the sum of two roots uses their common branch. -/
theorem cancel_root (h₂ : ∀ v, N (v+v) = 2 * N v) {a b : R}
    (ha : N (1-a) ≤ 1/2) (hb : N (1-b) ≤ 1/2) :
    N (a-b) ≤ N (a*a - b*b) := by
  have h : N ((1-a) + (1-b)) ≤ 1 := (map_add_le_add _ _ _).trans
    ((add_le_add ha hb).trans_eq (by norm_num))
  have hi : 2 * N (a-b) ≤ N (a*a - b*b) + N (a-b) := by
    rw [← h₂, show a-b+(a-b) = a*a - b*b + ((1-a) + (1-b)) * (a-b) by ring]
    refine (map_add_le_add _ _ _).trans (add_le_add le_rfl ?_)
    simpa using (map_mul_le_mul _ _ _).trans
      (mul_le_mul_of_nonneg_right h (apply_nonneg N (a-b)))
  linarith only [hi]

/-- Comparing squares before the shift costs a single omitted triangle.
This is valid in each finite-order seminorm, including the scalar case. -/
theorem root_error (h₂ : ∀ v, N (v+v) = 2 * N v) (hr : 1 ≤ r)
    (hδ : (r⁻¹)^(m+1) ≤ δ) {u : PowerSeries R} {v : R}
    (hu : radius N m r u ≤ 2) (ha : N (1-v) ≤ 1/2)
    (hb : N (1 - read m u) ≤ 1/2)
    (hsq : N (v*v - read m (u*u)) ≤ δ) :
    N (v - read m u) ≤ 5 * δ := by
  have h := (read_mul_error N m hr u u).trans
    (mul_le_mul hδ (mul_le_mul hu hu (apply_nonneg _ _) (by norm_num))
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      ((pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hδ))
  refine (cancel_root h₂ ha hb).trans ?_
  rw [show v*v-read m u*read m u = (v*v-read m (u*u)) -
    (read m u*read m u-read m (u*u)) by ring]
  exact (map_sub_le_add _ _ _).trans ((add_le_add hsq h).trans_eq (by ring))

/-- The marginal and the independent reference enter only once each. -/
theorem denominator_error (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (hδ : (r⁻¹)^(m+1) ≤ δ) {d u : PowerSeries R} {D U : R}
    (hd : radius N m r d ≤ 2) (hu : radius N m r u ≤ 2)
    (hU : N (1-U) ≤ 1/2) (h₁ : N (D - read m d) ≤ δ)
    (h₂ : N (U - read m u) ≤ 5 * δ) :
    N (D * U - read m (d*u)) ≤ 16 * δ := by
  have hpos := (apply_nonneg _ _).trans h₁
  have hU' : N U ≤ 2 := by
    have h : N U ≤ N 1 + N (1-U) := by simpa using map_sub_le_add N 1 (1-U)
    linarith only [h, hN, hU]
  have h₃ := (read_mul_error N m hr d u).trans
    (mul_le_mul hδ (mul_le_mul hd hu (apply_nonneg _ _) (by norm_num))
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hpos)
  have h₄ := (map_mul_le_mul N (D-read m d) U).trans
    (mul_le_mul h₁ hU' (apply_nonneg _ _) hpos)
  have h₅ := (map_mul_le_mul N (read m d) (U-read m u)).trans
    (mul_le_mul ((read_le_radius N m hr _).trans hd) h₂ (apply_nonneg _ _) (by norm_num))
  rw [show D * U - read m (d*u) = (D-read m d)*U + read m d * (U-read m u) +
    (read m d*read m u-read m (d*u)) by ring]
  exact (map_add_le_add _ _ _).trans
    ((add_le_add ((map_add_le_add _ _ _).trans (add_le_add h₄ h₅)) h₃).trans_eq (by ring))

/-- On a good atom, knowing only the errors of the unconditioned marked
numerator, marginal and two-point reference suffices. The size B of the
prediction is paid once, independently of the order and the word length. -/
theorem conditional_error (hN : N 1 ≤ 1) (h₂ : ∀ v, N (v+v) = 2 * N v)
    (hr : 1 ≤ r) (hδ : (r⁻¹)^(m+1) ≤ δ) (hB : 1 ≤ B)
    {d u f : PowerSeries R} {D U F : R}
    (hd : radius N m r d ≤ 2) (hu : radius N m r u ≤ 2)
    (hf : radius N m r f ≤ B)
    (hD : N (1-D) ≤ 1/2) (hU : N (1-U) ≤ 1/2)
    (hu' : N (1 - read m u) ≤ 1/2)
    (hmarg : N (D - read m d) ≤ δ)
    (href : N (U*U - read m (u*u)) ≤ δ)
    (hnum : N (D*U*F - read m (d*u*f)) ≤ δ) :
    N (F - read m f) ≤ 84 * δ * B := by
  have h₁ := root_error h₂ hr hδ hu hU hu' href
  have h₂' := denominator_error hN hr hδ hd hu hU hmarg h₁
  have hpos := (apply_nonneg _ _).trans hmarg
  have h₃ := (read_mul_error N m hr (d*u) f).trans
    (mul_le_mul hδ (mul_le_mul ((map_mul_le_mul _ _ _).trans
      (mul_le_mul hd hu (apply_nonneg _ _) (by norm_num))) hf (apply_nonneg _ _) (by norm_num))
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hpos)
  have h₄ := (map_mul_le_mul N (D*U - read m (d*u)) (read m f)).trans
    (mul_le_mul h₂' ((read_le_radius N m hr _).trans hf)
      (apply_nonneg _ _) ((apply_nonneg _ _).trans h₂'))
  have h₅ : N (D * (U * (F-read m f))) ≤ 21 * δ * B := by
    rw [show D * (U * (F-read m f)) = (D*U*F - read m (d*u*f)) -
      ((D*U-read m (d*u))*read m f + (read m (d*u)*read m f-read m (d*u*f))) by ring]
    refine (map_sub_le_add _ _ _).trans
      ((add_le_add hnum ((map_add_le_add _ _ _).trans (add_le_add h₄ h₃))).trans ?_)
    linarith only [le_mul_of_one_le_right hpos hB]
  linarith only [cancel_near_one hU (F-read m f), cancel_near_one hD (U * (F-read m f)), h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
