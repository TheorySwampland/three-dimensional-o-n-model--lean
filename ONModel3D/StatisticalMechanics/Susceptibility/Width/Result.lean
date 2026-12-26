module

public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Lower

/-! The transverse square-root bound in response/scale.md (1). Round the cube
root of the second moment to the next integer after multiplying by a fixed
factor. The uniform nearest-neighbour lower bound pays for rounding. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open Stiffness.Slab (fieldKernel)

variable {N : ℕ+} {i j : Fin N} {b B : ℝ}

theorem scale {m M β : ℝ} (hm : 0 < m) (hM : m ≤ M) (hB : 0 < B) (hβ : β ≤ B) :
    ∃ q : ℕ, 0 < q ∧ 384 * β * M ≤ (q : ℝ) ^ 3 ∧ M ≤ (q : ℝ) ^ 3 ∧
      (q : ℝ) ^ 2 ≤ (1 + 384 * B + (m ^ (1/3 : ℝ))⁻¹) ^ 2 * M ^ (2/3 : ℝ) := by
  let K := 1 + 384 * B
  let u := M ^ (1/3 : ℝ)
  let q := ⌈K * u⌉₊
  have hM0 := hm.trans_le hM
  have hu : 0 < u := by unfold u; positivity
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK0 := zero_lt_one.trans_le hK
  have hq : K * u ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : 0 < q := Nat.cast_pos.mp ((mul_pos hK0 hu).trans_le hq)
  have h3 : u ^ 3 = M := by
    rw [show u = M ^ (1/3 : ℝ) from rfl, ← Real.rpow_mul_natCast hM0.le]
    norm_num
  have h2 : u ^ 2 = M ^ (2/3 : ℝ) := by
    rw [show u = M ^ (1/3 : ℝ) from rfl, ← Real.rpow_mul_natCast hM0.le]
    norm_num
  have ht : K * M ≤ (q : ℝ) ^ 3 := by
    have hk : K ≤ K ^ 3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ (3 : ℕ) by decide)
    have hq3 := pow_le_pow_left₀ (mul_pos hK0 hu).le hq 3
    rw [mul_pow, h3] at hq3
    exact (mul_le_mul_of_nonneg_right hk hM0.le).trans hq3
  have he : 384 * β ≤ K := by unfold K; linarith only [hβ]
  refine ⟨q, hq0, (mul_le_mul_of_nonneg_right he hM0.le).trans ht,
    (le_mul_of_one_le_left hM0.le hK).trans ht, ?_⟩
  have hv : m ^ (1/3 : ℝ) ≤ u := Real.rpow_le_rpow hm.le hM (by norm_num)
  have h1 : 1 ≤ (m ^ (1/3 : ℝ))⁻¹ * u :=
    (one_le_inv_mul₀ (by positivity : 0 < m ^ (1/3 : ℝ))).mpr hv
  have hq1 : (q : ℝ) ≤ K * u + 1 := (Nat.ceil_lt_add_one (mul_pos hK0 hu).le).le
  rw [← h2, ← mul_pow, add_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hq1.trans (add_le_add le_rfl h1)) _

theorem upper (hN : 3 ≤ N.val) (hij : i ≠ j) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc b B, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      (∑' x, Real.sqrt (fieldKernel β i j h x)) ≤
        C * (Moment.radial (fieldKernel β i j h)) ^ (2/3 : ℝ) := by
  have hm := minimum_pos N hb B
  refine ⟨118 * (1 + 384 * B + (minimum N b B ^ (1/3 : ℝ))⁻¹) ^ 2, by positivity, ?_⟩
  intro β hβ h hh
  have h0 := hb.trans_le hβ.1
  obtain ⟨q,hq,hc,hq',hu⟩ := scale hm (lower hN hij hb hβ hh) hB hβ.2
  have H := Kernel.bound hN hij h0 hh.1
  refine (bound H (Kernel.le_one (by omega) h0 hh.1) hq hc hq').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
