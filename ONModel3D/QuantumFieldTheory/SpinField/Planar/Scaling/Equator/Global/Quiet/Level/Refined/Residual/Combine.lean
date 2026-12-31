module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two preparations on the same disk allow uniformly bounded
linear combinations. The factor lost in adding the operators is
paid for by halving the preparation index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction direction_unit direction_smul)
open Corner.Mix (Admissible reading_unit reading_mono reading_nonneg reading_smul Together)
open Form (Triple Domain conditional information)
open Blend (fee)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {x y z v Ω : H}
    {a b t r J K C : ℝ}

theorem combination (hx : Prepares M Ω x J) (hz : Prepares M Ω z K)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (ha : ‖(a:ℂ)‖ ≤ 3) (hb : ‖(b:ℂ)‖ ≤ 3)
    (he : v = (a:ℂ) • x + (b:ℂ) • z) (hn : ‖v‖ ≤ 1) :
    Prepares M Ω v (64*(J+K+1)) := by
  intro n hn'
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hp' := zero_lt_one.trans_le hp
  have hl := log_nonneg hp
  by_cases h : n < 16
  · refine ⟨0,zero_mem _,by rw [norm_zero]; positivity,?_⟩
    rw [_root_.zero_apply,sub_zero]
    refine hn.trans ?_
    rw [le_div_iff₀ hp']
    have h₁ : (n:ℝ) < 16 := by exact_mod_cast h
    linarith only [hJ,hK,h₁,hl,mul_nonneg hJ hl,mul_nonneg hK hl]
  let k := n/2
  have h₁ : 1 ≤ k := by unfold k; omega
  have h₂ : k+5 ≤ n := by unfold k; omega
  have h₃ : n ≤ 3*k := by unfold k; omega
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast h₁
  have hk' := zero_lt_one.trans_le hk
  have hi : (k:ℝ)+5 ≤ n := by exact_mod_cast h₂
  have hj : (n:ℝ) ≤ 3*k := by exact_mod_cast h₃
  obtain ⟨Y,hY,hm,hy⟩ := hx k h₁
  obtain ⟨Z,hZ,ho,hw⟩ := hz k h₁
  refine ⟨(a:ℂ) • Y + (b:ℂ) • Z,
    add_mem (M.commutant.toStarSubalgebra.smul_mem hY _) (M.commutant.toStarSubalgebra.smul_mem hZ _),
    (norm_add_le ..).trans ?_,?_⟩
  · rw [norm_smul,norm_smul]
    have hg : 6*exp k ≤ exp n := by
      have hh : 6 ≤ exp 5 := by linarith only [add_one_le_exp 5]
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
        ((exp_add ..).symm.trans_le (exp_le_exp.mpr hi))
    linarith only [hg,mul_le_mul ha hm (norm_nonneg _) (by norm_num),
      mul_le_mul hb ho (norm_nonneg _) (by norm_num)]
  have hq : 1+log k ≤ 1+log n := add_le_add le_rfl
    (log_le_log hk' (by linarith only [hi]))
  have hu (L : ℝ) (hL : 0 ≤ L) :
      L*(1+log k)/k ≤ 3*L*(1+log n)/n := by
    rw [div_le_div_iff₀ hk' hp']
    calc
      _ ≤ L*(1+log n)*(3*k) := mul_le_mul (mul_le_mul_of_nonneg_left hq hL) hj hp'.le (by positivity)
      _ = _ := by ring
  rw [he,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul ha (hy.trans (hu _ hJ)) (norm_nonneg _) (by norm_num))
    (mul_le_mul hb (hw.trans (hu _ hK)) (norm_nonneg _) (by norm_num))).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [hJ,hK,hl,mul_nonneg hJ hl,mul_nonneg hK hl]) hp'.le

structure Admits (x z v : H) : Prop where
  lower : 1 ≤ ‖v‖
  upper : ‖v‖ ≤ 3
  formula : ∃ a b : ℝ, |a| ≤ 3 ∧ |b| ≤ 3 ∧ v = (a:ℂ) • x + (b:ℂ) • z

omit [CompleteSpace H] in
theorem Admits.ne (h : Admits x z v) : v ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le h.lower)

theorem Admits.normalized (h : Admits x z v) (hx : Prepares M Ω x J) (hz : Prepares M Ω z K)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    Prepares M Ω (direction v) (64*(J+K+1)) := by
  obtain ⟨a,b,ha,hb,he⟩ := h.formula
  have hs (t : ℝ) (ht : |t| ≤ 3) : ‖((‖v‖⁻¹*t:ℝ):ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h.lower)).trans ht
  refine combination hx hz hJ hK (hs _ ha) (hs _ hb) ?_ ((norm_direction h.ne).le)
  rw [direction,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv,← smul_smul,← smul_smul,
    ← smul_add,← he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual
