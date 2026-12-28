module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Increment

/-! Rescaling a Taylor difference by its support radius cancels the
physical mesh. The remaining dyadic majorant is summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

def ray (C q : ℝ) (n : ℕ) := C * ((2:ℝ)^n)^48 * Real.exp (-q * 2^n)

theorem ray_nonneg {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (n : ℕ) : 0 ≤ ray C q n := by
  unfold ray
  positivity

theorem ray_summable (C : ℝ) {q : ℝ} (hq : 0 < q) : Summable (ray C q) := by
  have hi : Function.Injective (fun n : ℕ => (2:ℕ)^n) :=
    StrictMono.injective (fun _ _ h => pow_lt_pow_right₀ one_lt_two h)
  have hs := ((Real.summable_pow_mul_exp_neg_nat_mul 48 hq).comp_injective hi).mul_left C
  unfold ray
  simpa only [Function.comp_def,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hs

theorem ray_le {a y B C q : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hB : B ≤ C)
    (n : ℕ) (j : Fin 3)
    (hy : y ≤ B * a⁻¹^3 * (a * 2^n)^j.val * ((2:ℝ)^n)^45 * Real.exp (-q * 2^n)) :
    (203*a*2^n)^(3-j.val) * y ≤ ray (203^3*C) q n := by
  have hc : 0 ≤ C * a⁻¹^3 * (a * 2^n)^j.val * ((2:ℝ)^n)^45 * Real.exp (-q * 2^n) :=
    by positivity
  refine (mul_le_mul_of_nonneg_left (hy.trans (show
    _ ≤ C * a⁻¹^3 * (a * 2^n)^j.val * ((2:ℝ)^n)^45 * Real.exp (-q * 2^n) by gcongr))
    (by positivity : 0 ≤ (203*a*2^n)^(3-j.val))).trans ?_
  have hev : 3-j.val+j.val = 3 := Nat.sub_add_cancel (by omega)
  have hn : (203:ℝ)^(3-j.val) ≤ 203^3 := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_assoc (203:ℝ),mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ (a * 2^n)^(3-j.val))) hc).trans_eq ?_
  unfold ray
  rw [show (203:ℝ)^3 * (a * 2^n)^(3-j.val) *
      (C * a⁻¹^3 * (a * 2^n)^j.val * ((2:ℝ)^n)^45 * Real.exp (-q * 2^n)) =
      203^3 * C * a⁻¹^3 * ((a*2^n)^(3-j.val) * (a*2^n)^j.val) *
        ((2:ℝ)^n)^45 * Real.exp (-q * 2^n) by ring,← pow_add,hev]
  field_simp

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
