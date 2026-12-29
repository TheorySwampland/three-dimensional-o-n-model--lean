module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reading
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A linear coordinate of the original white report estimates the
untruncated magnetic window with its exact Gaussian variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics Finset
open Equator.Window.Ramp.Budget.Trial.Relay (reading reading_apply)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report.White.Predict (Coord noisy sample_independent)
open StatisticalMechanics.FixedCenter.Large.Window (noise integral_linear_sq)
open scoped Real

open Stress.Fixed.Construction.Displacement.Report.Gaussian (Table)

variable {F U : Finset Site}

def select (s : ℝ) (hF : F ⊆ U) (i : Fin 2) : ↥F ↪ Coord (Belt.table s U) :=
  ⟨fun x => (⟨x.val,hF x.property⟩,i), fun _ _ e => Subtype.ext (congrArg (fun y =>
    y.1.val) e)⟩

/-- The original uniform window, with each observation read in spin units. -/
def estimate (X s : ℝ) (hF : F ⊆ U) (a : ℝ) (i : Fin 2)
    (z : Table (Coord (Belt.table s U))) : ℝ :=
  ∑ x : ↥F, ((a/F.card)/√(s/X)) * z (select s hF i x)

theorem continuous_estimate (X s : ℝ) (hF : F ⊆ U) (a : ℝ) (i : Fin 2) :
    Continuous (estimate X s hF a i) :=
  continuous_finsetSum _ (fun x _ => continuous_const.mul (continuous_apply (select s hF i x)))

theorem estimate_noisy {X s : ℝ} (hX : 0 < X) (hs : 0 < s) (hF : F ⊆ U) (a : ℝ)
    (i : Fin 2) (σ : SpinConfiguration 2) (z : Table (Coord (Belt.table s U))) :
    estimate X s hF a i (noisy X (Belt.table s U) (σ,z)) =
      reading F a σ i + estimate X s hF a i z := by
  have hp : √(s/X) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hs hX)).ne'
  unfold estimate
  rw [reading_apply, Finset.mul_sum, ← Finset.sum_coe_sort F]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((a/F.card)/√(s/X)) * (z (select s hF i x) + √(s/X) * (σ x.val).val i) = _
  field_simp
  ring

private theorem select_noise (s : ℝ) (hF : F ⊆ U) (i : Fin 2) :
    MeasurePreserving (fun z : Table (Coord (Belt.table s U)) => z ∘ select s hF i)
      (Report.Gaussian.law (Coord (Belt.table s U))) (noise ↥F) := by
  have h := sample_independent Report.Gaussian.normal (select s hF i)
  rw [Measure.infinitePi_eq_pi] at h
  exact h

theorem estimate_square {X s : ℝ} (hX : 0 < X) (hs : 0 < s) (hF : F ⊆ U)
    (hN : F.Nonempty) (a : ℝ) (i : Fin 2) :
    Integrable (fun z => estimate X s hF a i z ^ 2) (Report.Gaussian.law (Coord (Belt.table s U))) ∧
      (∫ z, estimate X s hF a i z ^ 2 ∂Report.Gaussian.law (Coord (Belt.table s U))) =
        X / s * a^2 / F.card := by
  let c := (a/F.card)/√(s/X)
  have hp := select_noise s hF i
  obtain ⟨hi,he⟩ := integral_linear_sq (fun _ : ↥F => c)
  refine ⟨hp.integrable_comp_of_integrable hi,?_⟩
  change (∫ z, (fun v : ↥F → ℝ => (∑ x, c * v x)^2)
    (z ∘ select s hF i) ∂Report.Gaussian.law (Coord (Belt.table s U))) = _
  have hg : Continuous (fun v : ↥F → ℝ => (∑ x, c * v x)^2) :=
    (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)).pow _
  have hm := integral_map (μ := Report.Gaussian.law (Coord (Belt.table s U)))
    hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hp.map_eq] at hm
  refine hm.symm.trans (he.trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hN' : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hN)
  dsimp only [c]
  rw [div_pow, Real.sq_sqrt (div_pos hs hX).le, div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
end
