module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Positive
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Rotation of the plane of two axes by an eighth of a turn. A ferromagnetic
action with a field along the first axis keeps nonnegative coefficients, and
the difference of the squares of the two axes becomes a product,
uniform-phase-diagram/arm/radial.md, lines 109–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open LayerBridge.Capacity (turn hasDerivAt_turn_coord generator turn_zero turn_other integral_turn)
open PhaseDiagram.Length (pole_apply inner_pole)
open Projection

variable {I E : Type} {N : ℕ+} {a b : Fin N}

/-- One over the square root of two. -/
def slant : ℝ := Real.cos (Real.pi / 4)

theorem slant_pos : 0 < slant := by
  rw [slant, Real.cos_pi_div_four]
  positivity

theorem slant_sq : 2 * slant ^ 2 = 1 := by
  rw [slant, Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

theorem turn_solve (hab : a ≠ b) (t : ℝ) (σ : I → Spin N) (i : I) :
    Real.cos t * (turn a b (fun _ => 1) t σ i).val a + Real.sin t * (turn a b (fun _ => 1) t σ i).val b =
        (σ i).val a ∧
      Real.cos t * (turn a b (fun _ => 1) t σ i).val b - Real.sin t * (turn a b (fun _ => 1) t σ i).val a =
        (σ i).val b := by
  let x (t : ℝ) := (turn a b (fun _ => 1) t σ i).val a
  let y (t : ℝ) := (turn a b (fun _ => 1) t σ i).val b
  have hx (t : ℝ) : HasDerivAt x (-y t) t := by
    refine (hasDerivAt_turn_coord a b a (fun _ => 1) t σ i).congr_deriv ?_
    simp [y, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hab]
  have hy (t : ℝ) : HasDerivAt y (x t) t := by
    refine (hasDerivAt_turn_coord a b b (fun _ => 1) t σ i).congr_deriv ?_
    simp [x, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hab.symm]
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.cos t * x t + Real.sin t * y t) 0 t :=
    (((Real.hasDerivAt_cos t).mul (hx t)).add ((Real.hasDerivAt_sin t).mul (hy t))).congr_deriv
      (by ring)
  have h2 (t : ℝ) : HasDerivAt (fun t => Real.cos t * y t - Real.sin t * x t) 0 t :=
    (((Real.hasDerivAt_cos t).mul (hy t)).sub ((Real.hasDerivAt_sin t).mul (hx t))).congr_deriv
      (by ring)
  have e1 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  have e2 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) t 0
  have hx0 : x 0 = (σ i).val a := by simp only [x, turn_zero]
  have hy0 : y 0 = (σ i).val b := by simp only [y, turn_zero]
  simp only [Real.cos_zero, Real.sin_zero, hx0, hy0, one_mul, zero_mul, add_zero, sub_zero] at e1 e2
  exact ⟨e1, e2⟩

/-- The configuration after the rotation. -/
def turned (a b : Fin N) (σ : I → Spin N) : I → Spin N := turn a b (fun _ => 1) (-(Real.pi / 4)) σ

theorem turned_first (hab : a ≠ b) (σ : I → Spin N) (i : I) :
    (turned a b σ i).val a = slant * ((σ i).val a + (σ i).val b) := by
  obtain ⟨h1, h2⟩ := turn_solve hab (-(Real.pi / 4)) σ i
  rw [Real.cos_neg, Real.sin_neg, Real.sin_pi_div_four, ← Real.cos_pi_div_four] at h1 h2
  have := slant_sq
  unfold slant at this ⊢
  change (turn a b (fun _ => 1) (-(Real.pi / 4)) σ i).val a = _
  linear_combination (-(turn a b (fun _ => 1) (-(Real.pi / 4)) σ i).val a) * this +
    Real.cos (Real.pi / 4) * h1 + Real.cos (Real.pi / 4) * h2

theorem turned_second (hab : a ≠ b) (σ : I → Spin N) (i : I) :
    (turned a b σ i).val b = slant * ((σ i).val b - (σ i).val a) := by
  obtain ⟨h1, h2⟩ := turn_solve hab (-(Real.pi / 4)) σ i
  rw [Real.cos_neg, Real.sin_neg, Real.sin_pi_div_four, ← Real.cos_pi_div_four] at h1 h2
  have := slant_sq
  unfold slant at this ⊢
  change (turn a b (fun _ => 1) (-(Real.pi / 4)) σ i).val b = _
  linear_combination (-(turn a b (fun _ => 1) (-(Real.pi / 4)) σ i).val b) * this +
    Real.cos (Real.pi / 4) * h2 - Real.cos (Real.pi / 4) * h1

/-- The rotation acting on polynomials. -/
def slope (a b : Fin N) : Poly I N →ₐ[ℝ] Poly I N := aeval fun x =>
  if x.2 = a then C slant * (X (x.1, a) + X (x.1, b)) else
    if x.2 = b then C slant * (X (x.1, b) - X (x.1, a)) else X x

theorem slope_first (i : I) : slope a b (X (i, a) : Poly I N) = C slant * (X (i, a) + X (i, b)) := by
  rw [slope, aeval_X, ite_eq_left rfl]

theorem slope_second (hab : a ≠ b) (i : I) :
    slope a b (X (i, b) : Poly I N) = C slant * (X (i, b) - X (i, a)) := by
  rw [slope, aeval_X, ite_eq_right hab.symm, ite_eq_left rfl]

theorem slope_other {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) (i : I) :
    slope a b (X (i, k) : Poly I N) = X (i, k) := by
  rw [slope, aeval_X, ite_eq_right ha, ite_eq_right hb]

theorem ev_slope (hab : a ≠ b) (p : Poly I N) (σ : I → Spin N) :
    ev (slope a b p) σ = ev p (turned a b σ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [ev_C, show slope a b (C c : Poly I N) = C c from (slope a b).commutes c, ev_C]
  | add p q hp hq => rw [map_add, ev_add, ev_add, hp, hq]
  | mul_X p x hp =>
    obtain ⟨i, k⟩ := x
    rw [map_mul, ev_mul, ev_mul, hp, ev_X]
    congr 1
    by_cases ha : k = a
    · subst ha
      simp only [slope_first, ev_mul, ev_C, ev_add, ev_X, turned_first hab]
    by_cases hb : k = b
    · subst hb
      simp only [slope_second hab, ev_mul, ev_C, ev_sub, ev_X, turned_second hab]
    · rw [slope_other ha hb, ev_X]
      exact (turn_other ha hb _ _ σ i).symm

theorem slant_C : 2 * (C slant : Poly I N) ^ 2 = 1 := by
  rw [← map_pow, show (2 : Poly I N) = C 2 from (map_ofNat C 2).symm, ← C_mul, slant_sq, C_1]

/-- Polynomials with nonnegative coefficients after the rotation. -/
def Aligned (a b : Fin N) (p : Poly I N) : Prop := Positive (slope a b p)

theorem Aligned.add {p q : Poly I N} (hp : Aligned a b p) (hq : Aligned a b q) :
    Aligned a b (p + q) := by
  rw [Aligned, map_add]
  exact Positive.add hp hq

theorem Aligned.mul {p q : Poly I N} (hp : Aligned a b p) (hq : Aligned a b q) :
    Aligned a b (p * q) := by
  rw [Aligned, map_mul]
  exact Positive.mul hp hq

theorem Aligned.pow {p : Poly I N} (hp : Aligned a b p) (n : ℕ) : Aligned a b (p ^ n) := by
  rw [Aligned, map_pow]
  exact Positive.pow hp n

theorem Aligned.sum {κ : Type*} {s : Finset κ} {f : κ → Poly I N}
    (h : ∀ k ∈ s, Aligned a b (f k)) : Aligned a b (∑ k ∈ s, f k) := by
  rw [Aligned, map_sum]
  exact Positive.sum h

theorem aligned_C {c : ℝ} (hc : 0 ≤ c) : Aligned a b (C c : Poly I N) := by
  rw [Aligned, show slope a b (C c : Poly I N) = C c from (slope a b).commutes c]
  exact positive_C hc

theorem aligned_zero : Aligned a b (0 : Poly I N) := by
  simpa using aligned_C (I := I) (a := a) (b := b) le_rfl

theorem aligned_one : Aligned a b (1 : Poly I N) := by
  simpa using aligned_C (I := I) (a := a) (b := b) zero_le_one

theorem aligned_first (i : I) : Aligned a b (X (i, a) : Poly I N) := by
  rw [Aligned, slope_first]
  exact (positive_C slant_pos.le).mul ((positive_X _).add (positive_X _))

/-- The product of two spins is unchanged. -/
theorem slope_contact (hab : a ≠ b) (i j : I) :
    slope a b (∑ k, X (i, k) * X (j, k) : Poly I N) = ∑ k, X (i, k) * X (j, k) := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
  simp only [map_add, map_mul, map_sum, slope_first, slope_second hab]
  have h : ∑ k ∈ (Finset.univ.erase a).erase b, slope a b (X (i, k) : Poly I N) *
      slope a b (X (j, k)) = ∑ k ∈ (Finset.univ.erase a).erase b, X (i, k) * X (j, k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 := Finset.mem_erase.mp hk
    have h2 := Finset.mem_erase.mp h1.2
    rw [slope_other h2.1 h1.1, slope_other h2.1 h1.1]
  rw [h]
  linear_combination (X (i, a) * X (j, a) + X (i, b) * X (j, b)) * slant_C (I := I) (N := N)

theorem aligned_contact (hab : a ≠ b) (i j : I) :
    Aligned a b (∑ k, X (i, k) * X (j, k) : Poly I N) := by
  rw [Aligned, slope_contact hab]
  exact Positive.sum fun k _ => (positive_X _).mul (positive_X _)

theorem aligned_pairing (hab : a ≠ b) (i j : I) : Aligned a b (pairing a b i j : Poly I N) := by
  have h : slope a b (pairing a b i j : Poly I N) = X (i, a) * X (j, b) + X (i, b) * X (j, a) := by
    simp only [pairing, map_sub, map_mul, slope_first, slope_second hab]
    linear_combination (X (i, a) * X (j, b) + X (i, b) * X (j, a)) * slant_C (I := I) (N := N)
  rw [Aligned, h]
  exact ((positive_X _).mul (positive_X _)).add ((positive_X _).mul (positive_X _))

variable [Fintype I]

theorem total_slope (hab : a ≠ b) (S p : Poly I N) :
    total (slope a b S) (slope a b p) = total S p := by
  simp only [total, ev_slope hab]
  exact integral_turn a b (fun _ => 1) (-(Real.pi / 4)) fun σ => ev p σ * Real.exp (ev S σ)

theorem total_nonneg_aligned (hab : a ≠ b) {S p : Poly I N} (hS : Aligned a b S)
    (hp : Aligned a b p) : 0 ≤ total S p := by
  rw [← total_slope hab]
  exact total_nonneg hS hp

theorem sum_total_le_aligned (hab : a ≠ b) {S T p : Poly I N} (hS : Aligned a b S)
    (hT : Aligned a b T) (hp : Aligned a b p) (s : Finset ℕ) :
    ∑ D ∈ s, (D.factorial : ℝ)⁻¹ * total S (p * T ^ D) ≤ total (S + T) p := by
  have h := sum_total_le (S := slope a b S) (T := slope a b T) (p := slope a b p) hS hT hp s
  simp only [← map_pow, ← map_mul, ← map_add, total_slope hab] at h
  exact h

variable [Fintype E]

theorem positive_act {u v : E → I} {J : E → ℝ} {h : I → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) : Positive (act a u v J h (0 : Poly I N)) :=
  ((Positive.sum fun e _ => (positive_C (hJ e)).mul (Positive.sum fun _ _ =>
    (positive_X _).mul (positive_X _))).add (Positive.sum fun i _ =>
      (positive_C (hh i)).mul (positive_X _))).add positive_zero

theorem aligned_act (hab : a ≠ b) {u v : E → I} {J : E → ℝ} {h : I → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) : Aligned a b (act a u v J h (0 : Poly I N)) :=
  ((Aligned.sum fun e _ => (aligned_C (hJ e)).mul (aligned_contact hab _ _)).add
    (Aligned.sum fun i _ => (aligned_C (hh i)).mul (aligned_first _))).add aligned_zero


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
