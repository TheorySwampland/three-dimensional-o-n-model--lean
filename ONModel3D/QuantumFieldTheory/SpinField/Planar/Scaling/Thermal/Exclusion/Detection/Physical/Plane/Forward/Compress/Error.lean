module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Draw
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Replace the observation in a cell by a common draw. An
approximation of its likelihood constant on the cell suffices.
The estimate is simultaneous in all bounded joint tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Recovery.Relay.Label (integrable_bound)
open scoped Classical Topology

namespace Compress

variable {Ω S : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {b : Ω → S}
    {F : S → Ω → ℝ}
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {w : S → ℝ} {δ : ℝ}

theorem redraw_error (hle : μ ≤ ν) (hb : Measurable b) (hw : ∀ s, |w s| ≤ 1)
    (hc : ∀ᵐ x ∂ν, |(μ.rnDeriv ν x).toReal - w (b x)| ≤ δ)
    (hf : ∀ s, Measurable (F s)) (hu : ∀ s x, |F s x| ≤ 1) :
    |(∫ x, F (b x) x ∂μ) -
      ∑ s, μ.real (b ⁻¹' {s}) * ∫ x, F s x ∂draw ν ρ (b ⁻¹' {s})| ≤
      ν.real Set.univ * (δ * 2) := by
  let a s := ∫ x, F s x ∂draw ν ρ (b ⁻¹' {s})
  have hm (s) : |a s| ≤ 1 :=
    (abs_integral_le_integral_abs (μ := draw ν ρ (b ⁻¹' {s})) (f := F s)).trans
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
        (.of_forall (hu s))).trans_eq (by rw [integral_const,probReal_univ,one_smul]))
  let G := fun x => F (b x) x - a (b x)
  have hF : Measurable (fun x => F (b x) x) := by
    have h : Measurable (fun p : S × Ω => F p.1 p.2) :=
      measurable_from_prod_countable_right hf
    exact h.comp (hb.prodMk measurable_id)
  have ha : Measurable (fun x => a (b x)) := (measurable_of_countable a).comp hb
  have hG : Measurable G := hF.sub ha
  have hB (x) : |G x| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (hu _ _) (hm _)).trans_eq (by norm_num))
  have hi := integrable_bound (μ := μ) hF (.of_forall fun x => hu _ x)
  have hj := integrable_bound (μ := μ) ha (.of_forall fun x => hm (b x))
  have hk : Integrable (fun x => (μ.rnDeriv ν x).toReal * G x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hle.absolutelyContinuous).mpr (hi.sub' hj)
  have hw' : Integrable (fun x => w (b x) * G x) ν := by
    refine integrable_bound (C := 2) (((measurable_of_countable w).comp hb).mul hG) (.of_forall fun x => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw (b x))).trans (hB x)
  have hh : (∫ x, w (b x) * G x ∂ν) = 0 :=
    cell_center ρ hb (fun s => integrable_bound (hf s) (.of_forall (hu s))) w
  have hcomp : |(∫ x, (μ.rnDeriv ν x).toReal * G x ∂ν) - (∫ x, w (b x) * G x ∂ν)| ≤
      ν.real Set.univ * (δ * 2) := by
    rw [← integral_sub hk hw']
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (integrable_const (δ * 2)) ?_).trans_eq (by rw [integral_const,smul_eq_mul]))
    filter_upwards [hc] with x hx
    rw [← sub_mul,abs_mul]
    exact mul_le_mul hx (hB x) (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [integral_toReal_rnDeriv_mul hle.absolutelyContinuous,hh,sub_zero] at hcomp
  unfold G at hcomp
  rw [integral_sub hi hj,integral_key hb a] at hcomp
  exact hcomp

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
