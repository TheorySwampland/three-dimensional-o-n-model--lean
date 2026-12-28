module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

/-! A bounded magnetic observation approximating a normalized
exterior direction gives a bounded witness for the actual thermal
bond projection. Both choices of sign are allowed on every mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Critical Filter MeasureTheory Bond
open Prediction (Probe normalized normalized_bounded)
open Stress.Fixed (IsBoundedObservable gibbsAverage gibbsAverage_finite)
open Stress.Fixed.Construction (gibbsAverage_tower)
open scoped InnerProductSpace

variable {ν : State} {n : ℕ} {ε : ℝ} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

theorem ball_inside (hn : 0 < n) : ball (n : ℝ) ⊆ box (n-1) := by
  intro x hx
  refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
  have hi : |(x i : ℝ)| < (n : ℝ) :=
    (NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point x) i).trans_lt
      (mem_ball.mp hx)
  have h : |x i| < (n : ℤ) := by exact_mod_cast hi
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  omega

theorem normalized_ball (ν : State) (n : ℕ) :
    gibbsAverage (ball n) (normalized ν n) = (fun σ => wall ν n 0 σ / Unit.p ν n) := by
  funext σ
  unfold gibbsAverage normalized
  rw [integral_div, wall_origin]
  exact congrArg (· / Unit.p ν n)
    (gibbsAverage_finite (Unit.U ν 0).continuous.measurable (ball n) σ)

theorem bounded_witness {c : ℝ} (hc : |c| = 1) (δ : Spacing) (F : Bond.Test)
    (h : ‖c • ((Unit.p ν n)⁻¹ • P ν n 0) - read ν hS f δ F‖ < ε) :
    ∃ Z : Probe, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ ‖F‖) ∧
      (∫ σ, (gibbsAverage (ball n) (normalized ν n) σ - Z σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2 := by
  let V := sample ν hS f δ F
  let G := c • ((Unit.p ν n)⁻¹ • wall ν n 0) - V
  refine ⟨fun σ => c * V σ, .of_continuous (continuous_const.mul V.continuous), ?_, ?_⟩
  · intro σ
    rw [abs_mul, hc, one_mul, ← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  have he : ‖ContinuousMap.toLp 2 ν.toMeasure ℝ G‖ < ε := by
    simpa only [G, V, map_sub, map_smul, P, Bond.read] using h
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) he.le 2)
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp, normalized_ball]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [starRingEnd_apply, star_trivial, G, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rcases abs_eq_abs.mp (hc.trans abs_one.symm) with h₁ | h₁ <;> rw [h₁] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
