module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Replace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Continuous

/-! Approximate a bounded cylinder directly in the desired prediction norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Detect (Row freeCube gibbsAverage)
open Detect.Approximation (values continuous_values values_dependsOn)
open Detect.Displacement.Report (wall support)
open Stress.Fixed.Construction.Displacement.Fold (polynomial scale)
open Stress.Fixed.Construction.Displacement.Report (Expansion.mono Expansion.properties)

variable {β δ d N : ℝ} {K n p r m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}

open Stress.Fixed.Construction.Displacement.Approximation (Values fit_continuous)
open Detect.Approximation (defined integral_norm)

theorem replace_high {f : Values m → ℝ} (hf : Continuous f) (hu : ∀ y, |f y| ≤ 1)
    (c : Fin m → Fin 2) {B : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ r : ℕ, 1 ≤ r → ∀ w : Fin m → Site → ℝ, (∀ j x, |w j x| ≤ B / scale ν (3*r)) →
        ∃ Y ∈ polynomial ν n r, ∀ k : ℕ, 3*r ≤ k →
          high β p ((fun σ => f (values r w c σ)) - Y) k ≤ δ := by
  let ρ := Signal.rate (27*B^2)
  have hρ : 0 < ρ := Signal.rate_pos _
  have hm : (1:ℝ) ≤ 1 + 2*m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm₀ : (0:ℝ) < 1 + 2*m := zero_lt_one.trans_le hm
  obtain ⟨q,hq⟩ := fit_continuous hf hu (ρ/p) (by positivity) (δ/(1+2*m)) (by positivity)
  obtain ⟨n,hn⟩ := defined B q
  refine ⟨n,fun β ν hν r hr w hw => ⟨_,hn ν r w c hw,fun k hk => ?_⟩⟩
  have hc := continuous_values r w c
  have ht : Continuous fun σ => MvPolynomial.eval (values r w c σ) q :=
    (MvPolynomial.continuous_eval q).comp hc
  have hi {g : SpinConfiguration 2 → ℝ} (hg : Continuous g) :
      Integrable g (freeCube β k).toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle (σ : SpinConfiguration 2) :
      |f (values r w c σ) - MvPolynomial.eval (values r w c σ) q|^p ≤
        (δ/(1+2*m))^p * Real.exp (ρ * ‖values r w c σ‖^2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (hq _) p).trans_eq ?_
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 2
    field_simp
  refine le_of_pow_le_pow_left₀ hp.ne' hδ.le ((high_wall hp (by omega : 0 < k)
    ((hf.comp hc).sub ht)).trans ?_)
  refine (integral_mono (hi (((hf.comp hc).sub ht).abs.pow p)) (hi (by fun_prop)) hle).trans ?_
  rw [integral_const_mul]
  have hab : box (3*r) ⊆ box k := Cut.box_subset hk
  refine (mul_le_mul_of_nonneg_left (integral_norm hν hB hr c hw hab) (by positivity)).trans ?_
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_self_pow₀ hm hp.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
