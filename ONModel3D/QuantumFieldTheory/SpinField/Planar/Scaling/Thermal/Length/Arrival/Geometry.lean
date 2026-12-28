module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free

/-! At a sufficiently large dyadic separation the outer endpoints
remain away from every sampled site. All cubes at admissible centers
fit simultaneously in all sufficiently large free volumes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical Filter

variable {a A : ℝ} {B i j p t N : ℕ} {z : Site} {e : Site × Site}

theorem separation (hp : 1 + 33 * (B : ℝ) ≤ a * 2^p) (hij : i + p ≤ j) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2^j ∧ (2 : ℝ)^j ≤ 2^p * s ∧
      (s : ℝ) + (↑(3 * (11 * (B * 2^i)) : ℕ) : ℝ) ≤ a * 2^j := by
  let s : ℕ := 2^(j-p)
  have hl : 2^i ≤ s := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : s ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he : (2 : ℝ)^j = 2^p * s := by
    rw [show (s : ℝ) = 2^(j-p) by unfold s; push_cast; rfl,← pow_add,
      Nat.add_sub_of_le (show p ≤ j by omega)]
  refine ⟨s,one_le_pow₀ one_le_two,hu,he.le,?_⟩
  have hv : (2 : ℝ)^i ≤ s := by exact_mod_cast hl
  push_cast
  rw [he,← mul_assoc a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg s))
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg B)]

theorem far {s : ℕ} {x : ↥(box N)} (hs : 1 ≤ s)
    (hx : (s : ℝ) + (↑(3 * t : ℕ) : ℝ) ≤ ‖x.val-z‖) : ¬ cube z t x := by
  intro hc
  have he : (t : ℝ) < (s : ℝ) + (↑(3*t : ℕ) : ℝ) := by
    exact_mod_cast (show t < s + 3*t by omega)
  exact (not_lt_of_ge (mem_box_norm.mp hc)) (he.trans_le hx)

theorem room (a A : ℝ) (j t : ℕ) :
    ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      e.1 ∈ box N ∧ e.2 ∈ box N ∧ ∀ x ∈ box t, z+x ∈ box N := by
  filter_upwards [eventually_ge_atTop (2^j : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1+A)*2^j + t)]
    with N hN ht z e he
  obtain ⟨hxy,hx,_⟩ := Finset.mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hxy
  refine ⟨Cut.box_subset hN h₁,Cut.box_subset hN h₂,fun x h => mem_box_norm.mpr ?_⟩
  have hy := mem_box_norm.mp h₁
  rw [Nat.cast_pow,Nat.cast_two] at hy
  have hz : ‖z‖ ≤ (1+A)*2^j := by
    have h := norm_le_norm_sub_add z e.1
    rw [norm_sub_rev] at h
    linarith only [h,hy,hx.2]
  exact (norm_add_le z x).trans ((add_le_add hz (mem_box_norm.mp h)).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
