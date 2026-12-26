module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Parity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel

/-! The response at the empty word only sees square center charges
when the test is even in each difference angle. For these charges
the second harmonic has mean zero, and the product of two second
harmonics gives two products of nonnegative Fourier coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Endpoint.Fold (law first second)
open Endpoint.Fold.Base

variable {I E : Type}

theorem probe_eq (r : I → ℝ) (z : Sample I) (i : I) :
    1 - 2 * second r z i ^ 2 = (1 - r i ^ 2) + r i ^ 2 * re (z.2 i ^ 2) := by
  have h := real_sub_pair (z.2 i) (z.2 i) 1
  rw [div_self', show re (1 : Circle) = 1 by simp [re], one_mul, mul_one, mul_one, ← sq] at h
  rw [second, show re (z.2 i ^ 2) = 1 - 2 * im (z.2 i) ^ 2 by linarith only [h]]
  ring

theorem turn_double (z : Sample I) (i : I) :
    re ((turn I * z).2 i ^ 2) = -re (z.2 i ^ 2) := by
  have h : quarter ^ 2 = -1 := by
    apply Circle.ext
    rw [Circle.coe_pow, Circle.coe_neg, Circle.coe_one]
    exact Complex.I_sq
  change re ((quarter * z.2 i) ^ 2) = _
  rw [mul_pow, h]
  simp [re]

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem scan_nil (P : Test I) (r : I → ℝ) (p : XY.Charge I) :
    scan g P r p [] = ∫ z, density g r p z * P z.1 (second r z) ∂law I := by
  simp [scan, Endpoint.Fold.Step.insert, Endpoint.Fold.word, Endpoint.Fold.cost, density]

theorem scan_one (r : I → ℝ) (p : XY.Charge I) :
    scan g 1 r p [] = ∫ z, density g r p z ∂law I := by
  simp only [scan_nil, Pi.one_apply, mul_one]

private theorem integral_neg_of_shift (F : Sample I → ℝ) (s : Sample I)
    (h : ∀ z, F (s * z) = -F z) : (∫ z, F z ∂law I) = 0 := by
  have hm : (∫ z, F (s * z) ∂law I) = ∫ z, F z ∂law I :=
    integral_mul_left_eq_self (μ := (product I).prod (product I)) F s
  simp only [h, integral_neg] at hm
  exact neg_eq_self.mp hm

theorem integral_double (r : I → ℝ) (p : XY.Charge I) (i : I) :
    (∫ z, density g r p z * re (z.2 i ^ 2) ∂law I) = 0 := by
  apply integral_neg_of_shift _ (turn I)
  intro z
  rw [turn_density, turn_double, mul_neg]

theorem integral_even_zero (r : I → ℝ) (p : XY.Charge I)
    (hp : ¬∃ q : XY.Charge I, p = q ^ 2) (F : Sample I → ℝ)
    (hs : ∀ s : I → Circle, s ^ 2 = 1 → ∀ z, F ((s, s) * z) = F z) :
    (∫ z, density g r p z * F z ∂law I) = 0 := by
  obtain ⟨s, hs', hn⟩ : ∃ s : I → Circle, s ^ 2 = 1 ∧ p s ≠ 1 := by
    by_contra! h
    exact hp (Endpoint.Fold.square_charge p h)
  have hsign : p s = -1 :=
    (Endpoint.Fold.sign_of_square (by rw [← map_pow, hs', map_one] : p s ^ 2 = 1)).resolve_left hn
  apply integral_neg_of_shift _ (s, s)
  intro z
  have hc := Endpoint.Fold.cost_sign g 1 0 r z hs'
  simp only [Endpoint.Fold.cost, zero_apply, add_zero, one_mul] at hc
  rw [hs s hs' z, density, Prod.fst_mul, hc, map_mul, hsign]
  simp [density, re]

variable {r : I → ℝ}

theorem scan_one_nonneg (h0 : 0 ≤ r) (p : XY.Charge I) : 0 ≤ scan g 1 r p [] := by
  rw [scan_one]
  by_cases hp : ∃ q : XY.Charge I, p = q ^ 2
  · obtain ⟨q, rfl⟩ := hp
    rw [integral_density g h0]
    exact sq_nonneg _
  · have h := integral_even_zero g r p hp (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at h
    exact h.ge

private theorem integral_square_pair (h0 : 0 ≤ r) (q d : XY.Charge I) :
    (∫ z, density g r (q ^ 2) z * re ((d ^ 2) z.2) ∂law I) =
      Z g r (q / d) * Z g r (q * d) := by
  have ha : (q / d) * (q * d) = q ^ 2 := by
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_pow]
    abel
  have hb : (q * d) / (q / d) = d ^ 2 := by
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_pow]
    abel
  simpa only [ha, hb] using pair_integral g h0 (q / d) (q * d)

theorem integral_double_pair (h0 : 0 ≤ r) (q : XY.Charge I) (i j : I) :
    (∫ z, density g r (q ^ 2) z * (re (z.2 i ^ 2) * re (z.2 j ^ 2)) ∂law I) =
      (Z g r (q / (evaluation i * evaluation j)) * Z g r (q * (evaluation i * evaluation j)) +
       Z g r (q / (evaluation i / evaluation j)) * Z g r (q * (evaluation i / evaluation j))) / 2 := by
  let a := evaluation i * evaluation j
  let b := evaluation i / evaluation j
  have he (z : Sample I) :
      density g r (q ^ 2) z * (re (z.2 i ^ 2) * re (z.2 j ^ 2)) =
        (density g r (q ^ 2) z * re ((a ^ 2) z.2) +
         density g r (q ^ 2) z * re ((b ^ 2) z.2)) / 2 := by
    change _ = (density g r (q ^ 2) z * re ((z.2 i * z.2 j) ^ 2) +
      density g r (q ^ 2) z * re ((z.2 i / z.2 j) ^ 2)) / 2
    rw [mul_pow, div_pow, real_mul, real_div]
    ring
  simp only [he]
  rw [integral_div, integral_add (pair_integrable g r _ _) (pair_integrable g r _ _),
    integral_square_pair g h0 q a, integral_square_pair g h0 q b]

theorem integral_double_pair_nonneg (h0 : 0 ≤ r) (p : XY.Charge I) (i j : I) :
    0 ≤ ∫ z, density g r p z * (re (z.2 i ^ 2) * re (z.2 j ^ 2)) ∂law I := by
  by_cases hp : ∃ q : XY.Charge I, p = q ^ 2
  · obtain ⟨q, rfl⟩ := hp
    rw [integral_double_pair g h0]
    exact div_nonneg (add_nonneg (mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _))
      (mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _))) (by norm_num)
  · refine (integral_even_zero g r p hp (fun z => re (z.2 i ^ 2) * re (z.2 j ^ 2)) ?_).ge
    intro s hs z
    have hh (a : I) : s a ^ 2 = 1 := congrFun hs a
    simp only [Prod.snd_mul, Pi.mul_apply, mul_pow, hh, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
