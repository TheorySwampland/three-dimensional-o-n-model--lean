module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic

/-! First variation of a monic remainder in continuity/cone-heat.md,
lines 45–47 and 72–87. The inner variable is the parameter and the
outer variable is the argument of the polynomial being divided. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

def specialize (B : ℝ[X][X]) (u : ℝ) : ℝ[X] := B.map (evalRingHom u)

def variation (B : ℝ[X][X]) : ℝ[X] := (Bivariate.swap B).coeff 1

private theorem coeff_swap (B : ℝ[X][X]) (i j : ℕ) :
    ((Bivariate.swap B).coeff j).coeff i = (B.coeff i).coeff j := by
  induction B using Polynomial.induction_on' with
  | add B D hB hD => simp only [_root_.map_add, coeff_add, hB, hD]
  | monomial n p =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow,
      coeff_monomial_apply]
    by_cases h : n = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem coeff_variation (B : ℝ[X][X]) (i : ℕ) :
    (variation B).coeff i = (B.coeff i).coeff 1 :=
  coeff_swap B i 1

theorem coeff_specialize (B : ℝ[X][X]) (u : ℝ) (i : ℕ) :
    (specialize B u).coeff i = (B.coeff i).eval u := by
  rw [specialize, coeff_map]
  rfl

private theorem specialize_zero (B : ℝ[X][X]) :
    specialize B 0 = (Bivariate.swap B).coeff 0 := by
  ext i
  rw [coeff_specialize, coeff_swap, coeff_zero_eq_eval_zero]

theorem variation_add (A B : ℝ[X][X]) :
    variation (A + B) = variation A + variation B := by
  rw [variation, _root_.map_add, coeff_add]
  rfl

theorem variation_sub (A B : ℝ[X][X]) :
    variation (A - B) = variation A - variation B := by
  rw [variation, _root_.map_sub, coeff_sub]
  rfl

theorem variation_mul (A B : ℝ[X][X]) :
    variation (A * B) = variation A * specialize B 0 + specialize A 0 * variation B := by
  simp only [variation, _root_.map_mul, mul_coeff_one, specialize_zero, add_comm]

theorem variation_derivative (B : ℝ[X][X]) :
    variation B.derivative = (variation B).derivative := by
  ext i
  simp only [coeff_variation, coeff_derivative, mul_add, coeff_add, coeff_mul_natCast, mul_one]

theorem variation_map_C (p : ℝ[X]) : variation (p.map C) = 0 := by
  simp [variation, Bivariate.swap_map_C]

theorem variation_degree_le (B : ℝ[X][X]) : (variation B).degree ≤ B.degree := by
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro i hi
  rw [coeff_variation, coeff_eq_zero_of_degree_lt hi, coeff_zero]

theorem variation_natDegree_le (B : ℝ[X][X]) : (variation B).natDegree ≤ B.natDegree :=
  natDegree_le_natDegree (variation_degree_le B)

theorem variation_remainder (A B : ℝ[X][X]) (hb : B.Monic) :
    variation (A %ₘ B) =
      (variation A - specialize (A /ₘ B) 0 * variation B) %ₘ specialize B 0 := by
  have hm : (specialize B 0).Monic := hb.map (evalRingHom 0)
  symm
  refine (div_modByMonic_unique (variation (A /ₘ B)) (variation (A %ₘ B)) hm ⟨?_, ?_⟩).2
  · have he := congrArg variation (modByMonic_add_div A B)
    rw [variation_add, variation_mul] at he
    rw [eq_sub_iff_add_eq, add_assoc, add_comm (specialize B 0 * variation (A /ₘ B)),
      mul_comm (specialize (A /ₘ B) 0)]
    exact he
  · rw [specialize, hb.degree_map]
    exact (variation_degree_le _).trans_lt (degree_modByMonic_lt A hb)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
