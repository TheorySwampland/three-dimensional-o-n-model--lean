module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Small
import Mathlib.Tactic.Linarith

/-! Sum the losses up to the row's actual stopping level, without
conditioning the plan on a future successful outcome. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (epsilon margin)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)
    {U : Finset Site} {K A : ℝ} {f : Ω → ℝ}

theorem earned_zero (U : Finset Site) (f : Ω → ℝ) :
    t.earned U f 0 =
      ∫ ω, Energy.benefit (XY.freeState b).toMeasure (t.A U ω) f ∂(t.law U).toMeasure := by
  simp only [earned,benefit_start,integral_const,probReal_univ,one_smul]

theorem sum_pass (hU : U ⊆ move 0 (box (2*R))) (hb : t.Bounded) (hf : Test f 1)
    (hc : ∀ i < t.f, ∀ ω : t.Ω U, t.Local ω i (t.safe ω i) (t.benefitOf f)
      (fun a z => t.debit K ω i a z + N^(-(4:ℝ))))
    (hA : 0 ≤ A) (hd : ∀ i < t.f,
      (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U
        ∂(t.law U).toMeasure) ≤ A*N^(-(margin t.α/2))) :
    (∫ ω, Energy.benefit (XY.freeState b).toMeasure (t.A U ω) f ∂(t.law U).toMeasure) ≤
      t.earned U f t.f + t.J*(A+117649*t.J+343:ℝ)*N^(-epsilon t.α) := by
  let x := (A+117649*t.J+343:ℝ)*N^(-epsilon t.α)
  have h (i : ℕ) (hi : i ≤ t.f) : t.earned U f 0 ≤ t.earned U f i + i*x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hl : t.earned U f i ≤ t.earned U f (i+1) + x :=
        t.pass hU hi hb hf (hc i hi) hA (hd i hi)
      rw [Nat.cast_succ]
      linarith only [hl,ih (Nat.le_of_succ_le hi)]
  rw [← earned_zero,mul_assoc]
  refine (h t.f le_rfl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.stop.index) ?_))
  have hn := t.size.base
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
