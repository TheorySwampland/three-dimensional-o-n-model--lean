module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Near

/-! When the tested cube shrinks by k dyadic steps, the mean
mass reaching it is at most a fixed multiple of 2⁻ᵏ of the total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {D c K : ℝ} {B i j k L t N : ℕ}

def nearConstant (c K : ℝ) (B : ℕ) :=
  2 * ((20 * (B : ℝ) + 1)^3 * (4 * slidingConstant)) +
    Linear.price K B ^ 2 * (9 * slidingConstant)^2 * (slidingConstant / c)

theorem nearConstant_pos (hc : 0 < c) (K : ℝ) (B : ℕ) : 0 < nearConstant c K B := by
  have hs := slidingConstant_pos
  unfold nearConstant
  positivity

private theorem cost_algebra {s R X G P A : ℝ}
    (hs : 0 ≤ s) (hr : s ≤ R) (hx : 0 < X) (hg : 0 < G) (hA : 0 ≤ A)
    (he : X ≤ (slidingConstant / c) * R^2 * s * G) :
    2 * (A * s^3 * (4 * slidingConstant * X)) +
      (P ^ 2 / G) * (9 * slidingConstant * X) ^ 2 ≤
    (2 * (A * (4 * slidingConstant)) + P ^ 2 * (9 * slidingConstant)^2 *
      (slidingConstant / c)) * (s * R^2 * X) := by
  have hd := slidingConstant_pos
  have hu : s ^ 3 ≤ s * R ^ 2 := by
    rw [show 3 = 2 + 1 by decide, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hr 2) hs
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hA) (by positivity : 0 ≤ 4 * slidingConstant * X))
      zero_le_two).trans_eq (by ring)
  · rw [div_mul_eq_mul_div,div_le_iff₀ hg]
    exact (le_of_eq (by ring : P ^ 2 * (9 * slidingConstant * X) ^ 2 =
      P ^ 2 * (9 * slidingConstant)^2 * X * X)).trans
        ((mul_le_mul_of_nonneg_left he (by positivity :
          0 ≤ P ^ 2 * (9 * slidingConstant)^2 * X)).trans_eq (by ring))

theorem near_cost (b : Band) (hd : Density D c) (hc : 0 < c)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : L + 8 ≤ B) (hk : 3 * B ≤ 2^k)
    (hw : (2 : ℝ)^(i+k) * m b ≤ D)
    (h : Linear.Root (nonneg b) K N L i) (hN : 2^(i+k) + 10*(B*2^i) ≤ N)
    (z : Site) (hz : z ∈ box (2^(i+k))) :
    one (nonneg b) (i+k) (touches (N := N) (B*2^i) z) ≤
      ENNReal.ofReal (nearConstant c K B / 2^k * full b (i+k)) := by
  have ht : 3 * (B*2^i) ≤ 2^(i+k) := by
    rw [pow_add,mul_comm (2^i),← mul_assoc]
    exact Nat.mul_le_mul_right _ hk
  have hb : 1 ≤ B := by omega
  refine (near_sum b h hK hL hb (Nat.mul_le_mul_right _ hB) le_rfl ht hz hN).trans
    (ENNReal.ofReal_le_ofReal ?_)
  let s := (2 : ℕ)^i
  let R := (2 : ℕ)^(i+k)
  have hs : 1 ≤ s := one_le_pow₀ one_le_two
  have hr : (s : ℝ) ≤ R := Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
  have hcard : ((box (10*(B*s))).card : ℝ) ≤ (20 * (B:ℝ) + 1)^3 * (s:ℝ)^3 := by
    rw [Pressure.box_card,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [show (1:ℝ) ≤ s by exact_mod_cast hs]) 3
  have hu := inverse_density b hd hc (show i ≤ i+k by omega) hw
  have hx := positive (in_band b.property) R
  have hp := slidingConstant_pos
  have hg : 0 < g b i := free_axial_pos (in_band b.property).1 _
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ 4 * slidingConstant * X b R)) zero_le_two) le_rfl).trans ?_
  refine (cost_algebra (P := Linear.price K B) (A := (20 * (B:ℝ)+1)^3)
    (Nat.cast_nonneg s) hr hx hg (by positivity) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower b (i+k))
    (div_nonneg (nearConstant_pos hc K B).le (by positivity)))
  change nearConstant c K B * (s * (R:ℝ)^2 * X b R) ≤
    nearConstant c K B / 2^k * ((R:ℝ)^3 * X b R)
  rw [show (R : ℝ) = (s:ℝ) * 2^k by simp [R,s,pow_add]]
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
