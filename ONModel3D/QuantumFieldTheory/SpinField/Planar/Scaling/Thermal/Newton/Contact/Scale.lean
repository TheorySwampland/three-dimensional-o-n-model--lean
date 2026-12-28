module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Product
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Scale estimates in the unnormalized two-end sum. The sliding
bound is used in both directions with different numerators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian NonGaussian.Bridge

variable {C i j r R : ℕ} {D c : ℝ}

theorem lower (b : Band) (j : ℕ) :
    ((2^j : ℕ) : ℝ)^3 * X b (2^j) ≤ full b j := by
  have hp := positive (in_band b.property) (2^j)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 3) hp.le).trans ?_
  change _ * NonGaussian.boxSum (XY.freeState b) (2^j) ≤ _
  unfold full
  linarith only [(input b).boxVariance_lower (2^j)]

theorem slide (b : Band) (hr : 1 ≤ r) (h : r ≤ R) :
    X b R / (R : ℝ)^2 ≤ slidingConstant * (X b r / (r : ℝ)^2) := by
  have hs := free_regular (in_band b.property)
  exact sliding_of_reflection hs.reflection hs.symmetric hs.nonneg hr h

theorem row (b : Band) {x : Site} (hx : x ∈ box R) (hR : 1 ≤ R) :
    (∑ y ∈ box R, spinTwoPoint (XY.freeState b) (y-x)) ≤
      4 * slidingConstant * X b R := by
  refine (sum_spinTwoPoint_le (input b).positive.twoPoint_nonneg
    (fun _ hy => sub_mem_double_box hy hx)).trans ?_
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have ht := slide b hR (by omega : R ≤ 2 * R)
  rw [Nat.cast_mul,Nat.cast_two] at ht
  field_simp at ht
  rw [show (2 : ℝ)^2 = 4 by norm_num] at ht
  exact ht

theorem axial_large (b : Band) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    axial (XY.freeState b) (C * R) ≤
      (pointDecayConstant * slidingConstant / C) * (X b R / (R : ℝ)^3) := by
  have hs := Record.Axis.regular_upper (free_regular (in_band b.property))
    (Nat.mul_pos hC hR)
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hq : 0 < (C : ℝ) := Nat.cast_pos.mpr hC
  have ht := slide b hR (Nat.le_mul_of_pos_left R hC)
  refine hs.trans ?_
  change pointDecayConstant * (X b (C*R) / ((C*R : ℕ) : ℝ)^3) ≤ _
  calc
    _ = (pointDecayConstant / ((C*R : ℕ) : ℝ)) * (X b (C*R) / ((C*R : ℕ) : ℝ)^2) :=
      by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht
      (div_nonneg pointDecayConstant_pos.le (Nat.cast_nonneg _))).trans_eq (by
        rw [Nat.cast_mul]
        field_simp)

theorem inverse_density (b : Band) (hd : Density D c) (hc : 0 < c)
    (hij : i ≤ j) (hw : (2 : ℝ)^j * m b ≤ D) :
    X b (2^j) ≤ (slidingConstant / c) * ((2^j : ℕ) : ℝ)^2 * ((2^i : ℕ) : ℝ) * g b i := by
  have hh := dyadic_mono (in_band b.property) hij hw
  have hu := hd b b.property (2^i) (one_le_pow₀ one_le_two) (by simpa using hh)
  change c * (X b (2^i) / ((2^i : ℕ) : ℝ)^3) ≤ g b i at hu
  have hx := slide b (show 1 ≤ (2 : ℕ)^i from one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) hij)
  have hs := slidingConstant_pos
  rw [div_le_iff₀ (by positivity)] at hx
  refine hx.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
