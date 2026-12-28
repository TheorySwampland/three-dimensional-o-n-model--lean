module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Selection

/-!
# Numerical scales for the shear estimates

Polynomial degree at most twice N¹⁸ is enough for the full height
range. A real grid of spacing N⁻⁴⁶ has room for the tests of all
quadruples of positions in a word of length at most 2N.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

variable {N : ℝ}

def degree (N : ℝ) : ℕ := ⌈N ^ 18⌉₊

theorem degree_le (hN : 1 ≤ N) : (degree N : ℝ) ≤ 2 * N ^ 18 := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ N^18 by positivity)
  unfold degree
  linarith only [h, one_le_pow₀ (n := 18) hN]

theorem remainder (C : ℝ) : ∀ᶠ N : ℝ in atTop,
    10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((C + 13) / Real.log 2)]
    with N hN hc
  have h₁ : (C + 13) * N^17 ≤ (degree N : ℝ) * Real.log 2 := by
    calc
      _ ≤ N * Real.log 2 * N^17 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hlog).mp hc) (by positivity)
      _ = N^18 * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog.le
  have h₂ : (1 / 2 : ℝ)^degree N = Real.exp ((degree N : ℝ) * -Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have h₃ : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp 10]
  rw [h₂]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h₁, one_le_pow₀ (n := 17) hN,
    pow_le_pow_right₀ hN (by decide : 8 ≤ 17)]

theorem numerical_gap (hN : 2000 ≤ N) {r : ℝ} (hr : (N^4)⁻¹ ≤ r) :
    1320 * (N^120)⁻¹ < (r * (N^46)⁻¹)^2 := by
  have h : 1 ≤ N := by linarith only [hN]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (N^46)⁻¹)) 2)
  rw [← mul_inv, ← pow_add, inv_pow, ← pow_mul]
  change 1320 * (N^120)⁻¹ < (N^100)⁻¹
  rw [show N^120 = N^20 * N^100 by ring, mul_inv, ← mul_assoc]
  apply mul_lt_of_lt_one_left (by positivity)
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact (show 1320 < N by linarith only [hN]).trans_le
    (le_self_pow₀ h (by decide : 20 ≠ 0))

theorem numerical_cover {I : Type*} [Fintype I] (hN : 2000 ≤ N)
    (hc : (Fintype.card I : ℝ) ≤ (2*N)^4)
    (E : I → ℝ → Prop) (hs : ∀ i, Sparse (N^46)⁻¹ (E i)) :
    Cover (fun x => ∀ i, E i x) (degree N) := by
  have h : 1 ≤ N := by linarith only [hN]
  have hn : 0 < N := one_pos.trans_le h
  have hw : (Fintype.card I : ℝ) * 2 * (N^46)⁻¹ ≤ 32 * (N^42)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc zero_le_two)
      (by positivity : 0 ≤ (N^46)⁻¹)).trans_eq ?_
    field_simp
    ring
  refine cover_of_sparse E (by positivity) hs (hw.trans ?_) ?_
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hN, le_self_pow₀ h (by decide : 42 ≠ 0)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_le h) 2) (by norm_num : (0 : ℝ) ≤ 8))
    hw (by positivity) (by positivity)).trans ?_
  rw [show 8 * (2 * N^18)^2 * (32 * (N^42)⁻¹) = 1024 / N^6 by field_simp; ring,
    div_le_one (by positivity)]
  linarith only [hN, le_self_pow₀ h (by decide : 6 ≠ 0)]

/-- The same disk estimate works for the complex height argument and
for comparison of two real rotations. -/
theorem disk_bound {C B : ℝ} {E : ℝ → Prop} {f : ℂ → ℂ}
    (hrem : 10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8)))
    (he : Cover E (degree N)) (hd : DifferentiableOn ℂ f (ball 0 4))
    (hm : ∀ z ∈ ball (0 : ℂ) 4, ‖f z‖ ≤ Real.exp (C*N^17))
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, E y → ‖f y‖ ≤ B) :
    ‖f 0‖ ≤ 4 * B + Real.exp (-(3 * N^8)) :=
  (he.disk (Real.exp_pos _).le hd hm hb).trans (add_le_add le_rfl hrem)

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
