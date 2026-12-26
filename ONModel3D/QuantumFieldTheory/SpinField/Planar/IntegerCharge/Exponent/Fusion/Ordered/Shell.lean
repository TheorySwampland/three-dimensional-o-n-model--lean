module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! A gap between two scales puts the entire inner pair within
half the distance cutoff of the outer scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open QFTInfra.Foundation Estimate
open Quad (d d_triangle d_symm d_scale)

variable {H p s t : ℝ} {P : Pair}

theorem cut_pos (hH : 1 ≤ H) (hs : 0 < s) : 0 < cut H s :=
  div_pos hs (mul_pos zero_lt_two (zero_lt_one.trans_le hH))

theorem spread_one (hH : 1 ≤ H) : 1 ≤ spread H := by
  unfold spread
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hH)

theorem Gap.le (hps : Gap H p s) (hH : 1 ≤ H) (hp : 0 < p) : p ≤ s := by
  have hh : 1 ≤ 16 * H^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hH)
  exact (le_mul_of_one_le_left hp.le hh).trans hps

theorem Gap.left (hst : Gap H s t) (hH : 1 ≤ H) (hp : 0 < p) (h₁ : p ≤ s) :
    Gap H p t := by
  have hn : 0 ≤ 16 * H^2 := mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hH) _)
  exact (mul_le_mul le_rfl h₁ hp.le hn).trans hst

theorem Shell.width (hP : Shell H p P) : Estimate.width P ≤ 2*H*p := by
  have h₁ := (hP.band P.1 (by simp [ends])).2
  have h₂ := (hP.band P.2 (by simp [ends])).2
  rw [d_symm] at h₁
  exact (d_triangle P.1 P.2 0).trans (by linarith only [h₁,h₂])

theorem Shell.inner (hP : Shell H p P) (hps : Gap H p s) :
    Estimate.width P ≤ cut H s / 2 := by
  have hp := hP.pos
  have hH := zero_lt_one.trans_le hP.base
  refine hP.width.trans ?_
  rw [cut,le_div_iff₀ zero_lt_two,le_div_iff₀ (mul_pos zero_lt_two hH)]
  unfold Gap at hps
  linarith only [hps, show 0 < H^2*p by positivity]

theorem Shape.scale (hP : Shape H P) (hp : 0 < p) : Shell H p (p • P) := by
  change Shell H 1 P at hP
  refine ⟨hP.base,hp,fun he => hP.sep (smul_right_injective _ hp.ne' he),?_⟩
  have h (x : Point 2) (hx : x ∈ ends P) : p/H ≤ d 0 (p • x) ∧ d 0 (p • x) ≤ H*p := by
    obtain ⟨hl,hu⟩ := hP.band x hx
    rw [← (smul_zero p : p • (0 : Point 2) = 0),d_scale p hp]
    constructor
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hl hp.le
    · simpa only [mul_one,mul_comm p H] using mul_le_mul_of_nonneg_left hu hp.le
  intro x hx
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact h _ (by simp [ends])
  · exact h _ (by simp [ends])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
