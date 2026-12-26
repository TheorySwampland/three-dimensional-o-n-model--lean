module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Base.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Smooth

/-! Residual pair estimate including coincident labels. The square
completion uses the doubled common-angle charge and the sine signal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open Endpoint.Fold (law second)
open Endpoint.Fold.Base

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {r : I → ℝ}

private theorem expand (p : XY.Charge I) (G : ℝ) (i j : I) :
    (∫ z, density g r p z * pair G i j z.1 (second r z) ∂law I) =
      ((1 - r i ^ 2) * (1 - r j ^ 2) + G ^ 2) * (∫ z, density g r p z ∂law I) +
      (r i * r j) ^ 2 * (∫ z, density g r p z * (re (z.2 i ^ 2) * re (z.2 j ^ 2)) ∂law I) +
      (∫ z, density g r p z * re ((z.1 i / z.1 j) ^ 2) ∂law I) / 2 -
      2 * G * (∫ z, entry g r p i j z ∂law I) := by
  let D := density g r p
  let C (a : I) (z : Sample I) := re (z.2 a ^ 2)
  let A (z : Sample I) := re ((z.1 i / z.1 j) ^ 2)
  have hc (a : I) : Continuous (C a) :=
    continuous_re.comp (((continuous_apply a).comp continuous_snd).pow 2)
  have ha : Continuous A := continuous_re.comp (by fun_prop)
  have hd : Continuous D := continuous_density g r p
  have hi {F : Sample I → ℝ} (hF : Continuous F) : Integrable F (law I) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 := (hi hd).const_mul ((1 - r i ^ 2) * (1 - r j ^ 2) + G ^ 2)
  have h1 := (hi (hd.fun_mul (hc i))).const_mul (r i ^ 2 * (1 - r j ^ 2))
  have h2 := (hi (hd.fun_mul (hc j))).const_mul ((1 - r i ^ 2) * r j ^ 2)
  have h3 := (hi (hd.fun_mul ((hc i).fun_mul (hc j)))).const_mul ((r i * r j) ^ 2)
  have h4 := (hi (hd.fun_mul ha)).div_const 2
  have h5 := (hi (continuous_entry g r p i j)).const_mul (2 * G)
  have h (z : Sample I) : density g r p z * pair G i j z.1 (second r z) =
      ((1 - r i ^ 2) * (1 - r j ^ 2) + G ^ 2) * D z +
      (r i ^ 2 * (1 - r j ^ 2)) * (D z * C i z) +
      ((1 - r i ^ 2) * r j ^ 2) * (D z * C j z) +
      (r i * r j) ^ 2 * (D z * (C i z * C j z)) +
      (D z * A z) / 2 - 2 * G * entry g r p i j z := by
    rw [pair, probe_eq r z i, probe_eq r z j]
    unfold entry D C A
    ring
  simp only [h]
  have h01 := h0.fun_add h1
  have h012 := h01.fun_add h2
  have h0123 := h012.fun_add h3
  rw [integral_sub (h0123.fun_add h4) h5, integral_add h0123 h4, integral_add h012 h3,
    integral_add h01 h2, integral_add h0 h1]
  simp only [D, C, A, integral_const_mul, integral_div, integral_double, mul_zero, add_zero]

/-- Both probe labels may coincide. Odd sectors vanish, and the Gram estimate
in each even sector also covers zero-weight sectors. -/
theorem scan_pair (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) (G : ℝ) (i j : I) :
    (1 - r i ^ 2) * (1 - r j ^ 2) * scan g 1 r p [] ≤ scan g (pair G i j) r p [] := by
  rw [scan_nil, scan_nil]
  by_cases h : ∃ q : XY.Charge I, p = q ^ 2
  · obtain ⟨q, rfl⟩ := h
    have ht : (r i * r j) ^ 2 ≤ 1 := by
      have hle : r i * r j ≤ 1 := (mul_le_of_le_one_left (h0 j) (h1 i)).trans (h1 j)
      simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg (h0 i) (h0 j)) hle 2
    simp only [Pi.one_apply, mul_one]
    rw [expand g (q ^ 2) G i j, integral_density g h0, integral_double_pair g h0 q i j,
      integral_entry g h0]
    have hc := Gram.center g h0 q (evaluation i / evaluation j)
    change (∫ z, density g r (q ^ 2) z * re ((z.1 i / z.1 j) ^ 2) ∂law I) = _ at hc
    rw [hc]
    exact Gram.bound _ _ _ _ _ _ _ _ ht (Z_nonneg g r _) (Z_nonneg g r _)
  · simp only [Pi.one_apply]
    rw [integral_even_zero g r p h (fun _ => 1) (fun _ _ _ => rfl),
      integral_even_zero g r p h (fun z => pair G i j z.1 (second r z))
        (Gram.pair_sign G i j r), mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
