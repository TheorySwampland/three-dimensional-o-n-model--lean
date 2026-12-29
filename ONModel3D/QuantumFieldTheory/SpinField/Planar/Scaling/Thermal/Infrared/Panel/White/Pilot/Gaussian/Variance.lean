module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The variance of the linear report at the window's own thermal
magnetic unit, with the full row's susceptibility in the precision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay (reading offset offset_card_real offset_nonempty)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord noisy)
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial)
open scoped Real

theorem variance (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l R : ℕ), 1 ≤ l → l ≤ R →
      (R:ℝ)*m b ≤ 1 → ∀ (s : ℝ), 0 < s → ∀ (U : Finset Site) (hU : offset o l ⊆ U)
      (i : Fin 2),
      let ν := XY.freeState b
      let W := Belt.table s U
      let f := estimate (boxSum ν R) s hU (1 / leg ν l) i
      Integrable (fun z => (f z)^2) (Report.Gaussian.law (Coord W)) ∧
      (∫ z, (f z)^2 ∂Report.Gaussian.law (Coord W)) ≤ C * ((R:ℝ)/l)^3 / s := by
  obtain ⟨α,H,_,_,hH,h⟩ := Power.rows_of_current ht
  refine ⟨4096*H,one_le_mul_of_one_le_of_one_le (by norm_num) hH,?_⟩
  intro b o l R hl hlR hm s hs U hU i ν W f
  let F := offset o l
  have hrow := h b b.property R hm
  have hν := hrow.free
  have hX := hν.boxSum_pos R
  have hcard : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (offset_nonempty o l))
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hleg := Probe.leg_pos hν l
  have hax : 0 < axial ν l := hν.axial_pos l
  have hH₀ := zero_le_one.trans hH
  obtain ⟨hi,he⟩ := estimate_square hX hs hU (offset_nonempty o l) (1 / leg ν l) i
  refine ⟨hi,?_⟩
  have h₀ : boxSum ν R ≤ H * ((R:ℝ)^3 * axial ν l) :=
    ((Probe.volume hrow (hl.trans hlR) le_rfl).2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hν.regular.axial_antitone hlR)
        (by positivity)) hH₀)
  rw [show (∫ z, (f z)^2 ∂Report.Gaussian.law (Coord W)) = _ from he,
    div_pow, one_pow, Probe.leg_sq hν]
  calc
    _ = boxSum ν R / (s * axial ν l * F.card) := by
      change boxSum ν R / s * (1 / axial ν l) / F.card = _
      field_simp [hs.ne', hax.ne', hcard.ne']
    _ ≤ H * ((R:ℝ)^3 * axial ν l) / (s * axial ν l * F.card) :=
      div_le_div_of_nonneg_right h₀ (by positivity)
    _ = H * (R:ℝ)^3 / (s * F.card) := by field_simp [hax.ne']
    _ = (4096*H) * (R:ℝ)^3 / (s * (4096*F.card)) := by field_simp
    _ ≤ (4096*H) * (R:ℝ)^3 / (s * (l:ℝ)^3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (offset_card_real o l) hs.le)
    _ = _ := by rw [div_pow]; ring

theorem mean_noise {X s : ℝ} {F U : Finset Site} (hF : F ⊆ U) (a : ℝ) (i : Fin 2)
    {V : ℝ} (hi : Integrable (fun z => (estimate X s hF a i z)^2)
      (Report.Gaussian.law (Coord (Belt.table s U))))
    (hV : (∫ z, (estimate X s hF a i z)^2 ∂Report.Gaussian.law (Coord (Belt.table s U))) ≤ V) :
    (∫ z, |estimate X s hF a i z| ∂Report.Gaussian.law (Coord (Belt.table s U))) ≤ √V := by
  let μ := Report.Gaussian.law (Coord (Belt.table s U))
  let f := estimate X s hF a i
  have hs := OrderedPhase.Wick.abs_integral_mul_le_sqrt (ρ := μ) (f := fun z => |f z|)
    (g := fun _ => 1) (by simpa only [sq_abs] using hi) (by simp)
  have hh : (∫ z, |f z| ∂μ) ≤ √(∫ z, (f z)^2 ∂μ) := by
    simpa only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one,
      abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] using hs
  exact hh.trans (Real.sqrt_le_sqrt hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
