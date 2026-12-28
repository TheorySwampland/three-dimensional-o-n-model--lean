module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Height

/-! Choose the score truncation at half the available exponential rate.
Its reciprocal pays the velocity term, and its direct factor pays the
mean variation term. The four extra powers come from the count of
positions and one power of their displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

def gainPrice (k : ℕ) (W : Grid.Window) (D : ℝ) : ℝ :=
  3 * D + leverPrice k * 4 ^ 4 * D + speedPrice k W * 4 ^ 4

theorem gainPrice_pos (k : ℕ) (W : Grid.Window) {D : ℝ} (hD : 0 ≤ D) :
    0 < gainPrice k W D := by
  have h := leverPrice_pos k
  have h' := speedPrice_pos W k
  unfold gainPrice
  positivity

theorem gain_bound (k : ℕ) (W : Grid.Window) {M a D q t : ℝ}
    (hm : 1 ≤ M) (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hmax : t ≤ 4 * M) :
    let d := D * M ^ q * Real.exp (-(a * M))
    let L := Real.exp (a / 2 * M)
    d + 2 * d + (L * (leverPrice k * t ^ 4 * d) + speedPrice k W * t ^ 4 / L) ≤
      gainPrice k W D * M ^ (q + 4) * Real.exp (-(a / 2 * M)) := by
  let z := Real.exp (-(a / 2 * M))
  have hz : 0 < z := Real.exp_pos _
  have hm' := zero_lt_one.trans_le hm
  have hz' : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he : Real.exp (-(a * M)) = z * z := by
    rw [show -(a * M) = -(a / 2 * M) + -(a / 2 * M) by ring, Real.exp_add]
  have hpow : M ^ (q + 4) = M ^ q * M ^ (4 : ℕ) := by
    rw [Real.rpow_add hm', Real.rpow_ofNat]
  have ht' : t ^ 4 ≤ 4 ^ 4 * M ^ 4 := (pow_le_pow_left₀ ht hmax 4).trans_eq (mul_pow ..)
  have hv : 1 ≤ M ^ q := Real.one_le_rpow hm hq
  have hw : z ≤ M ^ 4 := hz'.trans (one_le_pow₀ hm)
  have h₁ := mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 3 * D * M ^ q * z)
  have h₂ := mul_le_mul_of_nonneg_left ht'
    (by have := leverPrice_pos k; positivity : 0 ≤ leverPrice k * D * M ^ q * z)
  have h₃ := mul_le_mul_of_nonneg_left
    (ht'.trans (le_mul_of_one_le_left (by positivity) hv))
    (by have := speedPrice_pos W k; positivity : 0 ≤ speedPrice k W * z)
  have ht₀ := add_le_add h₁ (add_le_add h₂ h₃)
  have hi : Real.exp (a / 2 * M) * z = 1 := by
    unfold z
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
  have he' : (Real.exp (a / 2 * M))⁻¹ = z := (Real.exp_neg _).symm
  dsimp only
  rw [he, hpow, div_eq_mul_inv _ (Real.exp (a / 2 * M)), he']
  change _ ≤ gainPrice k W D * _ * z
  unfold gainPrice
  linear_combination ht₀ + (leverPrice k * t ^ 4 * D * M ^ q * z) * hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
