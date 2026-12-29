module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip

/-! A fixed high even moment pays for clipping the means of the signed
answers on a thermal row. The clip also contracts the readout noise. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay (reading offset continuous_reading)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Stress.Fixed.Construction.Trim (clip excess clip_error)

theorem clip_lipschitz : LipschitzWith 1 (clip 1) := by
  change LipschitzWith 1 (fun z : ℝ => min 1 (max (-1) z))
  simpa only [id_eq] using (LipschitzWith.id.const_max (-1 : ℝ)).const_min 1

private theorem clip_power (k : ℕ) (hk : 1 ≤ k) (z : ℝ) :
    |z - clip 1 z| ≤ |z|^(2*k) := by
  rw [clip_error zero_le_one, excess]
  split
  · rename_i hz
    rw [mul_one, mul_one]
    exact (sub_le_self _ zero_le_one).trans
      ((pow_one _).ge.trans (pow_le_pow_right₀ hz.le (by omega)))
  · rw [mul_zero, mul_zero, sub_zero]
    exact pow_nonneg (abs_nonneg _) _

theorem clip_moment (ht : Current.BoundedTwist) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l : ℕ) (θ : ℝ) (i : Fin 2),
      1 ≤ l → (l:ℝ)*m b ≤ 1 → 0 ≤ θ →
      let ν := XY.freeState b
      let f := fun σ => θ * reading (offset o l) (1 / leg ν l) σ i
      (∫ σ, |f σ - clip 1 (f σ)| ∂ν.toMeasure) ≤ C * θ^(2*k) := by
  obtain ⟨C,hC,h⟩ := moment ht k
  refine ⟨C,hC,?_⟩
  intro b o l θ i hl hm hθ ν f
  let a := 1 / leg ν l
  let F := offset o l
  have hf : Continuous f := continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_reading F a))
  have hg : Continuous fun σ => θ^(2*k) * ‖reading F a σ‖^(2*k) :=
    continuous_const.mul ((continuous_reading F a).norm.pow _)
  refine (integral_mono ((hf.sub (clip_lipschitz.continuous.comp hf)).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun σ =>
      (clip_power k hk (f σ)).trans ?_)).trans ?_
  · change |θ * reading F a σ i|^(2*k) ≤ θ^(2*k) * ‖reading F a σ‖^(2*k)
    rw [abs_mul, abs_of_nonneg hθ, mul_pow]
    have hx : |reading F a σ i| ≤ ‖reading F a σ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (reading F a σ) i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_nonneg hθ _)
  · rw [integral_const_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h b o l hl hm) (pow_nonneg hθ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
