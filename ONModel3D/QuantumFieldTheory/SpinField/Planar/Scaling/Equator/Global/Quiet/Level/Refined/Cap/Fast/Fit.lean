module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preparation at a fixed positive angle allows an arbitrary constant in front of the logarithmic cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Blend (loss loss_pos Polynomial Affine Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C A ε P : ℝ} {m n : ℕ} {f : H → ℝ}

structure Fit (M : VonNeumannAlgebra H) (Ω x : H) (A k : ℝ) (Y : H →L[ℂ] H) : Prop where
  remote : Y ∈ M.commutant
  norm : ‖Y‖ ≤ exp (3*A*k)
  unit : ‖Y Ω‖ = 1
  error : ‖x-Y Ω‖ ≤ 2*exp (-k)

structure Ready (M : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) : Prop where
  one : 1 ≤ A
  unit : ‖x‖ = 1
  fit : ∀ k : ℝ, 1 ≤ k → ∃ Y, Fit M Ω x A k Y

theorem Ready.prepares (h : Ready M Ω x A) : Prepares M Ω x (6*A) := by
  intro n hn
  have ha := zero_lt_one.trans_le h.one
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hl := log_nonneg hn'
  have hh : 6*A ≤ 6*A*(1+log n) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl)
  by_cases he : (n:ℝ) ≤ 3*A
  · refine ⟨0,zero_mem _,by rw [norm_zero]; exact (exp_pos _).le,?_⟩
    simp only [_root_.zero_apply,sub_zero,h.unit,le_div_iff₀ hp]
    linarith only [he,hh,h.one]
  have hs : 0 < 3*A := by positivity
  obtain ⟨Y,hY⟩ := h.fit (n/(3*A)) ((one_le_div hs).mpr (le_of_not_ge he))
  refine ⟨Y,hY.remote,hY.norm.trans_eq (congrArg exp (mul_div_cancel₀ _ hs.ne')),
    hY.error.trans ?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp]
  have hd := (div_le_iff₀ hs).mp
    (show (n:ℝ)/(3*A) ≤ exp (n/(3*A)) by linarith only [add_one_le_exp (n/(3*A))])
  linarith only [hd,mul_le_mul_of_nonneg_right hh (exp_pos (n/(3*A))).le]

theorem Ready.uniform (h : Ready M Ω x A) (hy : Fit M Ω x A k Y) :
    Prepares M Ω (Y Ω) (12*A) := by
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hA := h.one
  have hu := log_nonneg hn'
  rcases le_total (3*A*k) (n:ℝ) with ht|ht
  · refine ⟨Y,hy.remote,hy.norm.trans (exp_le_exp.mpr ht),?_⟩
    rw [sub_self,norm_zero]
    positivity
  obtain ⟨Z,hZ,hl,he⟩ := h.prepares n hn
  have hh : 2*exp (-k) ≤ 6*A/n := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hn₀]
    linarith only [ht,mul_le_mul_of_nonneg_left (add_one_le_exp k) (zero_le_one.trans hA),hA]
  refine ⟨Z,hZ,hl,(norm_sub_le_norm_sub_add_norm_sub (Y Ω) x (Z Ω)).trans ?_⟩
  rw [norm_sub_rev (Y Ω) x]
  refine (add_le_add (hy.error.trans hh) he).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg (zero_le_one.trans hA) hu]) hn₀.le

theorem Ready.sequence (h : Ready M Ω x A) (hk : 1 ≤ k) :
    ∃ V : ℕ → H →L[ℂ] H, (∀ n : ℕ, Fit M Ω x A (k+n) (V n)) ∧
      (∀ n, Prepares M Ω (V n Ω) (12*A)) ∧ Tendsto (fun n => V n Ω) atTop (𝓝 x) := by
  choose V hv using fun n : ℕ => h.fit (k+n) (hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  refine ⟨V,hv,fun n => h.uniform (hv n),?_⟩
  have ht : Tendsto (fun n : ℕ => exp (-(k+n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_left _ k tendsto_natCast_atTop_atTop))
  have hz : Tendsto (fun n : ℕ => 2*exp (-(k+n))) atTop (𝓝 0) := by simpa using ht.const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) hz)
  rw [norm_sub_rev]
  exact (hv n).error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
