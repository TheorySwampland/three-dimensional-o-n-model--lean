module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two decompositions compare a unit vector with a nearby one.
The larger coefficient is applied only to their difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Real Mix
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} {t : ℝ}

private def extra (t : ℝ) (y w : H) := (t:ℂ) • y - (↑(t⁻¹):ℂ) • w

private def enlarged (t : ℝ) (y : H) := (↑(√(1+t^2)):ℂ) • y

private theorem pair_extra (ht : 0 < t) (y w : H) (T : H →L[ℂ] H) :
    expect (y+w) T + expect (extra t y w) T =
      expect (enlarged t y) T + expect (enlarged t⁻¹ w) T := by
  have he (s : ℝ) : (↑(√(1+s^2)):ℂ)^2 = 1+(s:ℂ)^2 := by
    exact_mod_cast sq_sqrt (show 0 ≤ 1+s^2 by positivity)
  rw [enlarged,enlarged,expect_smul,expect_smul,he,he]
  simp only [extra,expect_apply,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Complex.ofReal_inv]
  field_simp
  ring

private theorem extra_le (ht : 0 < t) (hu : t ≤ 1) (hy : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    ‖extra t y (x-y)‖ ≤ 2*t ∧ ‖enlarged t y‖ ≤ 2 ∧ ‖enlarged t⁻¹ (x-y)‖ ≤ 2*t := by
  have h₀ : t^2 ≤ 1 := pow_le_one₀ ht.le hu
  have h₁ : t⁻¹*‖x-y‖ ≤ t := by
    rw [inv_mul_le_iff₀ ht,← sq]
    exact hd.trans (pow_le_pow_of_le_one ht.le hu (by decide : 2 ≤ 8))
  have h₂ : √(1+(t⁻¹)^2) ≤ 2*t⁻¹ := by
    have h := one_le_pow₀ ((one_le_inv₀ ht).mpr hu) (n := 2)
    exact sqrt_le_iff.mpr ⟨by positivity,by linarith only [h]⟩
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (inv_pos.mpr ht).le,hy,mul_one,two_mul]
    exact add_le_add le_rfl h₁
  simp only [enlarged,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),hy,mul_one]
  refine ⟨sqrt_le_iff.mpr ⟨two_pos.le,by linarith only [h₀]⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ zero_le_two)

variable [CompleteSpace H] [Nontrivial H] {P Q F : VonNeumannAlgebra H}

theorem gain_compare (hf : Factor F) (hp : Approximable P) (hq : Approximable Q)
    (hpq : P ≤ Q) (hfq : Apart F Q)
    (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    gain F P Q x ≤ (1+t^2)*gain F P Q y + (1+(t⁻¹)^2)*gain F P Q (x-y) + 48*t := by
  have h := gain_pair_le hf hp hq hpq hfq (fun a _ => pair_extra ht y (x-y) a)
  have h₁ (r : ℝ) (z : H) : gain F P Q (enlarged r z) = (1+r^2) * gain F P Q z := by
    rw [enlarged,gain_smul _ _ _ (sqrt_pos.mpr (by positivity)),sq_sqrt (by positivity)]
  rw [show y+(x-y)=x by rw [add_comm,sub_add_cancel],h₁,h₁,hx,one_mul] at h
  obtain ⟨he,ha,hb⟩ := extra_le ht hu hy hd
  have h₂ := mul_le_mul ha hb (norm_nonneg _) zero_le_two
  linarith only [h,h₂,he,gain_nonneg hf hpq hfq (extra t y (x-y))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
