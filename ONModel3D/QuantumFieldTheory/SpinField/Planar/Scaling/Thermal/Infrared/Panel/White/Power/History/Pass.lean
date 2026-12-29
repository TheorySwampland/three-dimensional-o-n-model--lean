module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expected gain during a pass pays once for all collisions,
once for each child's approximation, and once for each erased table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (epsilon epsilon_le margin)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)
    {U : Finset Site} {i : ℕ} {K A : ℝ} {f : Ω → ℝ}

def earned (U : Finset Site) (f : Ω → ℝ) (i : ℕ) :=
  ∫ ω, ∫ z, t.benefitOf f ω i ∅ z ∂t.exits U ∂(t.law U).toMeasure

theorem inverse_le : N⁻¹ ≤ N^(-epsilon t.α) := by
  have h := t.resolution.growth
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one
    (by linarith only [epsilon_le h.pos h.small,h.small])

theorem exchange_sum (hU : U ⊆ move 0 (box (2*R))) (ω : t.Ω U) :
    ((t.selected ω).card : ℝ) * N^(-(4:ℝ)) ≤ 343*N^(-epsilon t.α) := by
  have h : ((t.selected ω).card : ℝ) ≤ 343*N^t.δ :=
    (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_coe _))).trans
      (t.size.candidates hU)
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg t.size.base.le _)).trans ?_
  rw [mul_assoc,← Real.rpow_add t.size.base]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le t.size.one
  have hg := t.resolution.growth
  linarith only [epsilon_le hg.pos hg.small,hg.small,t.size.upper]

private theorem fixed_pass (hU : U ⊆ move 0 (box (2*R))) (ω : t.Ω U)
    (hi : i < t.f) (hb : t.Bounded) (hf : Test f 1)
    (hc : t.Local ω i (t.safe ω i) (t.benefitOf f)
      (fun a z => t.debit K ω i a z + N^(-(4:ℝ)))) :
    (∫ z, t.benefitOf f ω i ∅ z ∂t.exits U) ≤
      (∫ z, t.benefitOf f ω (i+1) ∅ z ∂t.exits U) +
      (∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U) +
      (117649*t.J+343:ℝ)*N^(-epsilon t.α) := by
  have he := t.next ω hi (t.safe_adapted ω i)
    (fun a z => add_nonneg (t.debit_nonneg K ω i a z) (Real.rpow_nonneg t.size.base.le _)) hc
    (fun _ => (t.benefit_bounds hb hf _ _).2) (fun _ => (t.benefit_bounds hb hf _ _).1)
    (t.benefit_next ω f i)
  simp only [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he,t.unsafe_bound ω hU hi,t.exchange_sum hU ω]

theorem pass (hU : U ⊆ move 0 (box (2*R))) (hi : i < t.f) (hb : t.Bounded)
    (hf : Test f 1) (hc : ∀ ω : t.Ω U, t.Local ω i (t.safe ω i) (t.benefitOf f)
      (fun a z => t.debit K ω i a z + N^(-(4:ℝ))))
    (hA : 0 ≤ A)
    (hd : (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U
      ∂(t.law U).toMeasure) ≤ A*N^(-(margin t.α/2))) :
    t.earned U f i ≤ t.earned U f (i+1) + (A+117649*t.J+343:ℝ)*N^(-epsilon t.α) := by
  have hl := integral_mono (μ := (t.law U).toMeasure) Integrable.of_finite
    Integrable.of_finite (fun ω => t.fixed_pass hU ω hi hb hf (hc ω))
  rw [integral_add .of_finite .of_finite,integral_add .of_finite .of_finite,
    integral_const,probReal_univ,one_smul] at hl
  have hx : -(margin t.α/2) ≤ -epsilon t.α := by
    unfold margin epsilon
    linarith only [sq_nonneg t.α]
  have he := hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le t.size.one hx) hA)
  unfold earned
  linarith only [hl,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
