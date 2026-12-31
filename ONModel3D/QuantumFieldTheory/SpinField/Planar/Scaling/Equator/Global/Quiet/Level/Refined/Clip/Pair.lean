module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clip.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Below the inverse amplitude a zero operator suffices. Above
it the scaled difference of the two approximants fits in the
exponential budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip

open Filter MeasureTheory Real
open Fan (height budget capCost height_pos mass_pos height_gt)

variable {σ e k t : ℝ}

open Noise (cost_pos)
open Fan (capCost_pos)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y u v : H} {B : H →L[ℂ] H}

def expense (σ : ℝ) := Noise.cost σ*(widthCost σ+1) + 2*(capCost+1)

theorem expense_nonneg (hσ : 0 < σ) : 0 ≤ expense σ := by
  have := cost_pos σ
  have := widthCost_pos hσ
  have := capCost_pos
  unfold expense
  positivity

structure Pair (M : VonNeumannAlgebra H) (Ω x y : H) (σ e : ℝ) : Prop where
  near : ‖x-y‖ ≤ Noise.cost σ*e^2
  fit : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k : ℝ, 1 ≤ k → ∃ B ∈ M.commutant,
    ‖B‖ ≤ 2*budget t (height σ k) k ∧
    ‖x-y-B Ω‖ ≤ Noise.cost σ*(e*t) + 2*(capCost+1)/k

private theorem error (hσ : 0 < σ) (hk : 1 ≤ k) :
    Noise.cost σ*(gap σ k + 1/k) + 2*(capCost+1)/k ≤ expense σ*(1+log k)/k := by
  have h₀ := zero_lt_one.trans_le hk
  have ha := cost_pos σ
  have hb := capCost_pos
  have hl := log_nonneg hk
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (gap_le hσ hk) le_rfl) ha.le)
    le_rfl).trans ?_
  rw [← add_div,← mul_div_assoc,← add_div]
  unfold expense
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_nonneg ha.le hl,mul_nonneg hb.le hl,hl]) h₀.le

theorem Pair.prepares (a : Pair M Ω x y σ e) (hσ : 0 < σ) (he : 0 < e) (he' : e ≤ 1/32) :
    Prepares M Ω (((e⁻¹:ℝ) : ℂ) • (x-y)) (expense σ) := by
  intro n hn
  let k := (n:ℝ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast hn
  have hk₀ := zero_lt_one.trans_le hk
  have hs := gap_pos hσ hk
  have hi := error hσ hk
  have hb := capCost_pos
  have hz (h : e ≤ gap σ k + 1/k) :
      ‖((e⁻¹:ℝ):ℂ) • (x-y) - (0 : H →L[ℂ] H) Ω‖ ≤ expense σ*(1+log n)/n := by
    rw [_root_.zero_apply,sub_zero,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr he).le]
    refine (mul_le_mul_of_nonneg_left a.near (inv_pos.mpr he).le).trans ?_
    rw [show e⁻¹*(Noise.cost σ*e^2) = Noise.cost σ*e by field_simp]
    exact (mul_le_mul_of_nonneg_left h (cost_pos _).le).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*(capCost+1)/k)).trans hi)
  by_cases h : e ≤ gap σ k + 1/k
  · exact ⟨0,zero_mem _,by rw [norm_zero]; positivity,hz h⟩
  have ht : gap σ k ≤ 1 := by linarith only [h,he',one_div_pos.mpr hk₀]
  have hk' : e⁻¹ ≤ k := by
    rw [← one_div,div_le_iff₀ he,mul_comm,← div_le_iff₀ hk₀]
    linarith only [h,hs]
  have hk'' : 32 ≤ k := by
    refine le_trans ?_ hk'
    rw [← one_div,le_div_iff₀ he]
    linarith only [he']
  obtain ⟨B,hB,hu,hv⟩ := a.fit _ hs ht _ (one_le_pow₀ hk (n := 2))
  have ha : ‖B‖ ≤ 2*exp (k/4) :=
    hu.trans (mul_le_mul_of_nonneg_left (budget_le hσ hk ht) zero_le_two)
  refine ⟨((e⁻¹:ℝ):ℂ) • B,M.commutant.toStarSubalgebra.smul_mem hB _,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr he).le]
    exact (mul_le_mul hk' ha (norm_nonneg _) hk₀.le).trans (room hk'')
  rw [_root_.smul_apply,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr he).le]
  refine (mul_le_mul_of_nonneg_left hv (inv_pos.mpr he).le).trans (le_trans ?_ hi)
  rw [mul_add,show e⁻¹*(Noise.cost σ*(e*gap σ k)) = Noise.cost σ*gap σ k by field_simp]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (cost_pos _).le) ?_
  refine (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 2*(capCost+1)/k^2)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip
