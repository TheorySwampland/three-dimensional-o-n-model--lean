module

public import UniqueCFT.Conformal.DistributionTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Test
import Mathlib.Tactic.Ring

/-! Two solenoidal polynomial velocities. Their centered lattice
Jacobians pair with a symmetric traceless tensor through a single
diagonal entry at any nonzero mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open QFTInfra.Foundation UniqueCFT

inductive Motion where
  | dilation
  | special

namespace Motion

def weight : Motion → Point 2 → ℝ
  | dilation, _ => 1
  | special, x => 2 * x 0

def field : Motion → Point 2 → Point 2
  | dilation, x => x
  | special, x => wardVector (Pi.single 0 1) x

def axial : Motion → Point 2 → Point 2
  | dilation, x => (3 * x 0) • Pi.single 0 1
  | special, x => (3 * x 0 ^ 2) • Pi.single 0 1

def shear (m : Motion) (x : Point 2) := m.field x - m.axial x

def slope (w : Point 2 → Point 2) (h : ℝ) (x : Point 2) (i j : Fin 3) : ℝ :=
  (w (x + Pi.single i h) j - w (x - Pi.single i h) j) / (2 * h)

private theorem slope_shear_aux {h : ℝ} (hh : h ≠ 0) (m : Motion) (x : Point 2)
    (i j : Fin 3) :
    slope m.shear h x i j + slope m.shear h x j i =
      if i = j then (if i = 0 then -4 else 2) * m.weight x else 0 := by
  have he : 2 * h ≠ 0 := mul_ne_zero (by norm_num) hh
  rw [slope, slope, ← add_div, div_eq_iff he]
  cases m <;> simp only [shear, field, axial, weight, wardVector, sqLength,
    add_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_add,
    single_dotProduct, dotProduct_single, Pi.single_eq_same, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  all_goals
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [hi, Ne.symm] <;> ring
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp_all [Ne.symm] <;> ring

theorem divergence {h : ℝ} (hh : h ≠ 0) (m : Motion) (x : Point 2) :
    ∑ i, slope m.shear h x i i = 0 := by
  have d (i : Fin 3) := slope_shear_aux hh m x i i
  have a := d 0
  have b := d 1
  have c := d 2
  simp at a b c
  rw [Fin.sum_univ_three]
  linarith

theorem contraction {h : ℝ} (hh : h ≠ 0) (m : Motion) (x : Point 2)
    {T : Fin 3 → Fin 3 → ℝ} (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0) :
    ∑ i, ∑ j, T i j * slope m.shear h x i j = -3 * m.weight x * T 0 0 := by
  let g := slope m.shear h x
  have he : (∑ i, ∑ j, T i j * g i j) = ∑ i, ∑ j, T i j * g j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have hz : (∑ i, ∑ j, T i j * g i j) + (∑ i, ∑ j, T i j * g j i) =
      ∑ i, T i i * ((if i = 0 then -4 else 2) * m.weight x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, g, slope_shear_aux hh]
    simp
  rw [← he] at hz
  rw [Fin.sum_univ_three] at ht
  conv_rhs at hz => rw [Fin.sum_univ_three]
  norm_num at hz
  change (∑ i, ∑ j, T i j * g i j) = _
  linear_combination hz / 2 + m.weight x * ht

end Motion
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
