module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import UniqueCFT.Entropy.WordUnitary
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale for preparations with stretched exponential tails.
The logarithmic operator cost has degree sixteen and the approximation
error decays with degree fifteen. One unit of extra cost is reserved
for taking a difference of two preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Real
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {A C s : ℝ} {Y Z : H →L[ℂ] H}

structure SlitFit (M : VonNeumannAlgebra H) (Ω x : H) (A b s : ℝ) (Y : H →L[ℂ] H) : Prop where
  remote : Y ∈ M.commutant
  norm : ‖Y‖ ≤ exp (b*s^16)
  error : s^15 * ‖x-Y Ω‖ ≤ A

structure SlitReady (M : VonNeumannAlgebra H) (Ω x : H) (A b : ℝ) : Prop where
  one : 1 ≤ A
  at_scale : ∀ s : ℝ, 1 ≤ s → ∃ Y, SlitFit M Ω x A b s Y

abbrev SlitPrepared (M : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) :=
  SlitReady M Ω x A 2

theorem slit_prepared (hC : 0 ≤ C) (h : Prepares M Ω x C) :
    SlitPrepared M Ω x (1+18*C) := by
  refine ⟨le_add_of_nonneg_right (by positivity),fun s hs => ?_⟩
  let k := ⌈s^16⌉₊
  have hs' := zero_lt_one.trans_le hs
  have h₁ : 1 ≤ s^16 := one_le_pow₀ hs
  have h₂ : s^16 ≤ (k:ℝ) := Nat.le_ceil _
  have h₃ : (k:ℝ) ≤ 2*s^16 := by
    have h₄ : (k:ℝ) < s^16 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h₁,h₄]
  have hk := h₁.trans h₂
  have ht := zero_lt_one.trans_le hk
  obtain ⟨Y,hY,hn,he⟩ := h k (by exact_mod_cast hk)
  refine ⟨Y,hY,hn.trans (exp_le_exp.mpr h₃),?_⟩
  have hl : 1 + log k ≤ 18*s := by
    have hl₀ := Real.log_le_log ht h₃
    rw [log_mul two_ne_zero (pow_pos hs' 16).ne',log_pow] at hl₀
    push_cast at hl₀
    linarith only [hl₀,hs,log_le_sub_one_of_pos two_pos,log_le_sub_one_of_pos hs']
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hs'.le 15)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ ht]
  calc
    _ ≤ s^15 * (C*(18*s)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hC)
      (pow_nonneg hs'.le 15)
    _ = 18*C*s^16 := by ring
    _ ≤ (1+18*C)*k := mul_le_mul (le_add_of_nonneg_left one_pos.le) h₂
      (pow_nonneg hs'.le _) (by positivity)

theorem SlitPrepared.relax (h : SlitPrepared M Ω x A) : SlitReady M Ω x A 3 := by
  refine ⟨h.one,fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := h.at_scale s hs
  exact ⟨Y,hY.remote,hY.norm.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))),hY.error⟩

theorem SlitPrepared.sub (hx : SlitPrepared M Ω x A) (hy : SlitPrepared M Ω y A) :
    SlitReady M Ω (x-y) (2*A) 3 := by
  refine ⟨by linarith only [hx.one],fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := hx.at_scale s hs
  obtain ⟨Z,hZ⟩ := hy.at_scale s hs
  refine ⟨Y-Z,sub_mem hY.remote hZ.remote,?_,?_⟩
  · exact (norm_sub_le _ _).trans ((add_le_add hY.norm hZ.norm).trans
      ((exp_pair_le le_rfl).trans (exp_le_exp.mpr (by linarith only [one_le_pow₀ hs (n := 16)]))))
  have he : x-y-(Y-Z) Ω = (x-Y Ω)-(y-Z Ω) := by
    rw [sub_apply]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (pow_nonneg (zero_le_one.trans hs) 15)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add hY.error hZ.error

theorem SlitPrepared.move {U : unitary (H →L[ℂ] H)}
    (hy : SlitPrepared M Ω y A) (hU : U.val ∈ M.commutant) :
    SlitPrepared M Ω (U.val y) A := by
  refine ⟨hy.one,fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := hy.at_scale s hs
  refine ⟨U.val * Y,mul_mem hU hY.remote,?_,?_⟩
  · rw [CStarRing.norm_coe_unitary_mul]
    exact hY.norm
  · rw [mul_apply_eq_comp,← map_sub,Unitary.norm_map U]
    exact hY.error

theorem SlitFit.next_norm (hs : 1 ≤ s) (hy : SlitFit M Ω x A 3 s Y)
    (hz : SlitFit M Ω x A 3 (2*s) Z) : ‖Z-Y‖ ≤ exp (4*(2*s)^16) := by
  refine (norm_sub_le _ _).trans ((add_le_add hz.norm hy.norm).trans
    ((exp_pair_le ?_).trans (exp_le_exp.mpr ?_))) <;> linarith only [one_le_pow₀ hs (n := 16)]

theorem SlitFit.next_error (hs : 1 ≤ s) (hz : SlitFit M Ω x A 3 (2*s) Z) :
    s^15 * ‖x-Z Ω‖ ≤ A := by
  have h := zero_le_one.trans hs
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (show s ≤ 2*s by linarith only [h]) 15) (norm_nonneg (x-Z Ω))).trans hz.error

theorem SlitFit.difference (hs : 1 ≤ s) (hy : SlitFit M Ω x A 3 s Y)
    (hz : SlitFit M Ω x A 3 (2*s) Z) : s^15 * ‖(Z-Y) Ω‖ ≤ 2*A := by
  have he : (Z-Y) Ω = (x-Y Ω) - (x-Z Ω) := by
    rw [sub_apply]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (pow_nonneg (zero_le_one.trans hs) 15)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add hy.error (hz.next_error hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
