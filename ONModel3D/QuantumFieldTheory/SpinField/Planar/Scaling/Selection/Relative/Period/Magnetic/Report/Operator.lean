module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The color reading of an alphabet vector is linear. At depth
zero the remainder is chosen to recover this vector exactly, even
away from a physical magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass analytic_comp)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u Δ σ : ℝ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

def colors (mark : Fin 2 → A → ℝ) : Y →L[ℝ] Fin 2 → W :=
  ContinuousLinearMap.pi fun j => ∑ a, mark j a • ContinuousLinearMap.proj a

theorem colors_apply (mark : Fin 2 → A → ℝ) (U : Y) (j : Fin 2) :
    colors mark U j = ∑ a, mark j a • U a := by
  rw [colors,ContinuousLinearMap.pi_apply,_root_.sum_apply]
  rfl

structure Replacement {κ : Type} (F : Frame κ) (u Δ σ : ℝ) where
  base : Table.Map F.Tone
  factor : Table.Map F.Tone → ℝ
  first : Table.Map F.Tone → (Fin 2 → Mass F u) →L[ℝ] ℝ
  leg : Fin 2 → Table.Map F.Tone → Mass F u
  residual : ℕ → Table.Map F.Tone → Mass F u →L[ℝ] Mass F u
  initial : factor base = F.ratio.val^Δ
  analytic_factor : AnalyticAt ℝ factor base
  analytic_first : AnalyticAt ℝ first base
  analytic_leg : ∀ j, AnalyticAt ℝ (leg j) base
  analytic_residual : ∀ n, AnalyticAt ℝ (residual n) base
  decay : ∃ D > (0:ℝ), ∀ n, ‖residual n base‖ ≤ D * ((F.ratio.val^(Δ+2*σ))⁻¹)^n

namespace Replacement

variable (R : Replacement F u Δ σ) (mark : Fin 2 → A → ℝ)

def scalar (x : X) : Y →L[ℝ] ℝ := (R.first x).comp (colors mark)

def main (n : ℕ) (j : Fin 2) (x : X) : ℝ →L[ℝ] W :=
  ((R.factor x)⁻¹)^n • (1 : ℝ →L[ℝ] ℝ).smulRight (R.leg j x)

def color (mark : Fin 2 → A → ℝ) (j : Fin 2) : Y →L[ℝ] W :=
  (ContinuousLinearMap.proj j).comp (colors mark)

def rest (n : ℕ) (j : Fin 2) (x : X) : Y →L[ℝ] W :=
  if n = 0 then color mark j - (R.scalar mark x).smulRight (R.leg j x)
  else (R.residual n x).comp (color mark j)

theorem main_apply (n : ℕ) (j : Fin 2) (x : X) (s : ℝ) :
    R.main n j x s = ((R.factor x)⁻¹)^n • (s • R.leg j x) := rfl

theorem raw (j : Fin 2) (x : X) (U : Y) :
    R.main 0 j x (R.scalar mark x U) + R.rest mark 0 j x U = colors mark U j := by
  rw [main_apply,pow_zero,one_smul,rest,ite_eq_left rfl,_root_.sub_apply,
    ContinuousLinearMap.smulRight_apply,add_sub_cancel]
  rfl

theorem compressed {n : ℕ} (hn : n ≠ 0) (j : Fin 2) (x : X) (U : Y) :
    R.main n j x (R.scalar mark x U) + R.rest mark n j x U =
      ((R.factor x)⁻¹)^n • (R.first x (colors mark U) • R.leg j x) +
        R.residual n x (colors mark U j) := by
  rw [rest,ite_eq_right hn]; rfl

theorem analytic_scalar : AnalyticAt ℝ (R.scalar mark) R.base :=
  analytic_comp R.analytic_first analyticAt_const

theorem analytic_main (n : ℕ) (j : Fin 2) : AnalyticAt ℝ (R.main n j) R.base := by
  have hp : 0 < R.factor R.base := R.initial.symm ▸ Real.rpow_pos_of_pos F.ratio.property _
  exact ((R.analytic_factor.inv hp.ne').pow n).smul
    (((StrongDual.smulRightL ℝ ℝ W (1 : ℝ →L[ℝ] ℝ)).analyticAt _).comp (R.analytic_leg j))

theorem analytic_rest (n : ℕ) (j : Fin 2) :
    AnalyticAt ℝ (R.rest mark n j) R.base := by
  unfold rest
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
    exact analyticAt_const.sub (((StrongDual.smulRightL ℝ Y W).analyticAt_bilinear _).comp
      ((R.analytic_scalar mark).prod (R.analytic_leg j)))
  simp only [ite_eq_right hn]
  exact analytic_comp (R.analytic_residual n) analyticAt_const

end Replacement
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
