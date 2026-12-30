module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Fourier
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the scalar part of one factor from its linear
remainder. Each part is a map on a common product space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass analytic_comp)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u Δ σ : ℝ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

def grow (j : Mode A) : Bool := j.elim (fun _ => true) (fun _ => false)

def rate (F : Frame κ) (Δ σ : ℝ) (n : ℕ) (j : Mode A) (b : Bool) : ℝ :=
  j.elim (fun _ => if b then ((F.ratio.val^Δ)⁻¹)^n else ((F.ratio.val^(Δ+2*σ))⁻¹)^n)
    (fun _ => 1)

namespace Replacement

variable (R : Replacement F u Δ σ) (mark : Fin 2 → A → ℝ)

structure Uniform (D : ℝ) : Prop where
  one : 1 ≤ D
  main : ∀ n j, ‖R.main n j R.base‖ ≤ D * ((F.ratio.val^Δ)⁻¹)^n
  rest : ∀ n j, ‖R.rest mark n j R.base‖ ≤ D * ((F.ratio.val^(Δ+2*σ))⁻¹)^n

theorem uniform : ∃ D, R.Uniform mark D := by
  obtain ⟨K,hK,hk⟩ := R.decay
  let d (j) := max ‖R.main 0 j R.base‖
    (max ‖R.rest mark 0 j R.base‖ (K * ‖color (F := F) (u := u) mark j‖))
  let D := 1 + ∑ j, d j
  have hd j : 0 ≤ d j := le_max_of_le_left (norm_nonneg _)
  have h j : d j ≤ D := (Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hb : 0 < F.ratio.val := F.ratio.property
  refine ⟨D,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hd j),?_,?_⟩
  · intro n j
    have hm := (le_max_left _ _).trans (h j)
    rw [main,pow_zero,one_smul] at hm
    rw [main,R.initial]
    erw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  intro n j
  have hr := (le_max_right _ _).trans (h j)
  by_cases hn : n = 0
  · subst n
    rw [pow_zero,mul_one]
    exact (le_max_left _ _).trans hr
  rw [rest,ite_eq_right hn]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (hk n) (norm_nonneg _)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr) (by positivity)

def part (n : ℕ) (j : Mode A) (b : Bool) (x : X) : (ℝ × Y) →L[ℝ] W :=
  j.elim (fun i => if b then (R.main n i x).comp (ContinuousLinearMap.fst ℝ ℝ Y)
    else (R.rest mark n i x).comp (ContinuousLinearMap.snd ℝ ℝ Y))
    (fun a => if b then 0 else
      (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ ℝ Y))

theorem analytic_part (n : ℕ) (j : Mode A) (b : Bool) :
    AnalyticAt ℝ (R.part mark n j b) R.base := by
  cases j with
  | inl i =>
    cases b
    · exact analytic_comp (R.analytic_rest mark n i) analyticAt_const
    · exact analytic_comp (R.analytic_main n i) analyticAt_const
  | inr a => exact analyticAt_const

theorem part_true (n : ℕ) (j : Mode A) (x : X) (z : ℝ × Y) :
    R.part mark n j true x z = R.part mark n j true x (z.1,0) := by
  cases j <;> rfl

theorem part_false (n : ℕ) (j : Mode A) (x : X) (s : ℝ) :
    R.part mark n j false x (s,0) = 0 := by
  cases j with
  | inl i => exact map_zero (R.rest mark n i x)
  | inr a => rfl

variable {R mark} {D : ℝ}

theorem Uniform.part (h : R.Uniform mark D) (n : ℕ) (j : Mode A) (b : Bool) :
    ‖R.part mark n j b R.base‖ ≤ D * rate F Δ σ n j b := by
  cases j with
  | inl i =>
    cases b
    · exact ((R.rest mark n i R.base).opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Y)).trans
          (h.rest n i))
    · exact ((R.main n i R.base).opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Y)).trans
          (h.main n i))
  | inr a =>
    change _ ≤ D * 1
    rw [mul_one]
    cases b
    · refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h.one) fun z => ?_
      exact ((norm_le_pi_norm z.2 a).trans (norm_snd_le _)).trans
        (le_mul_of_one_le_left (norm_nonneg _) h.one)
    · change ‖(0 : ℝ × Y →L[ℝ] W)‖ ≤ D
      rw [norm_zero]
      exact zero_le_one.trans h.one

end Replacement
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
