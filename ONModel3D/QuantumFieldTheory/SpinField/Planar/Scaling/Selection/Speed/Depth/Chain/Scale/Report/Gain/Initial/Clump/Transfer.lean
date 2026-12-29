module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a rare true-angle observation to the free box of a larger wall. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Filter StatisticalMechanics NonGaussian Stress.Fixed
open Stress.Fixed.Construction
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

private theorem prediction_positive_eq {F : Observable} {L : ℕ}
    (hL : 0 < L) (hF : IsBoundedObservable F) (hpos : ∀ σ, 0 ≤ F σ) :
    prediction F L = ∫ σ, F σ ∂(freeCube L).toMeasure := by
  rw [prediction_eq_integral hF.1]
  calc
    _ = ∫ σ, ∫ τ, F τ ∂wallKernel L σ ∂(freeCube L).toMeasure :=
      integral_congr_ae (.of_forall fun _ => abs_of_nonneg (integral_nonneg hpos))
    _ = _ := wall_integral hL (hF.integrable _)

private theorem mirror_probability (ν : ProbabilityMeasure Ω) {F : Observable}
    (hF : IsBoundedObservable F) (hpos : ∀ σ, 0 ≤ F σ) (hunit : ∀ σ, F σ ≤ 1) (h : ℕ) :
    Shell.mirror ν F h ≤ Real.sqrt (∫ σ, F σ ∂ν.toMeasure) := by
  let refl (σ : Ω) := σ ∘ axisReflection 2 (2 * h)
  have hm : Measurable refl := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hb : IsBoundedObservable (F ∘ refl) := ⟨hF.1.comp hm, by
    obtain ⟨B, hB⟩ := hF.2
    exact ⟨B, fun σ => hB (refl σ)⟩⟩
  exact Real.sqrt_le_sqrt (integral_mono ((hF.mul hb).integrable _) (hF.integrable _)
    (fun σ => mul_le_of_le_one_right (hpos σ) (hunit (refl σ))))

theorem free_probability {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > (0 : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ (r L : ℕ), r₀ ≤ r → 2 * r ≤ L →
      ∀ (o : Site) (F : Observable), IsBoundedObservable F →
        DependsOn F (move o (box r) : Set Site) → (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
      (∫ σ, F σ ∂(free (move o (box (4 * L)))).toMeasure) ≤
        C * (((r : ℝ) / (L : ℝ)) ^ p + Real.sqrt (∫ σ, F σ ∂ν.toMeasure)) := by
  obtain ⟨C, hC, htr⟩ := Shell.transfers hν Current.bounded_twist hp
  obtain ⟨r₁, htr⟩ := eventually_atTop.mp htr
  refine ⟨C, hC, max 1 r₁, le_max_left _ _, fun r L hr hL o F hF hdep hu => ?_⟩
  have hr' : 0 < r := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hr)
  have hL' : 0 < L := by omega
  have hLf : 0 < (L : ℝ) := Nat.cast_pos.mpr hL'
  let X : Observable := F ∘ StatisticalMechanics.shift (-o)
  have hX : IsBoundedObservable X := ⟨hF.1.comp (continuous_shift _).measurable, by
    obtain ⟨B, hB⟩ := hF.2
    exact ⟨B, fun σ => hB (StatisticalMechanics.shift (-o) σ)⟩⟩
  have hXdep : DependsOn X (box r : Set Site) := by
    intro σ τ hστ
    apply hdep
    intro x hx
    exact hστ (-o + x) ((mem_move o (-o + x)).mp (by simpa using hx))
  have hXu (σ : Ω) : X σ ∈ Set.Icc (0 : ℝ) 1 := hu (StatisticalMechanics.shift (-o) σ)
  have hcancel (σ : Ω) : X (StatisticalMechanics.shift o σ) = F σ := by
    change F (StatisticalMechanics.shift (-o) (StatisticalMechanics.shift o σ)) = F σ
    congr 1
    funext i
    simp [StatisticalMechanics.shift, ← add_assoc]
  have hmean : (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    have he := (translationInvariant_iff ν).mp (Threshold.state_of_free hν).stationary (-o)
    calc
      _ = ∫ σ, F σ ∂(StatisticalMechanics.translate (-o) ν).toMeasure := by
        rw [StatisticalMechanics.translate, ProbabilityMeasure.toMeasure_map,
          integral_map (continuous_shift _).measurable.aemeasurable hF.1.aestronglyMeasurable]
        rfl
      _ = _ := by rw [he]
  have hfree :
      (∫ σ, F σ ∂(free (move o (box (4 * L)))).toMeasure) = prediction X L := by
    rw [prediction_positive_eq hL' hX (fun σ => (hXu σ).1)]
    have he := WallGate.shifted_integral hX.1 o (box (4 * L))
    simp_rw [hcancel] at he
    exact he
  have hsmall : prediction X r ≤ 1 := by
    rw [prediction_positive_eq hr' hX (fun σ => (hXu σ).1)]
    simpa using integral_mono (hX.integrable _) (integrable_const (1 : ℝ)) (fun σ => (hXu σ).2)
  let A := Real.sqrt (∫ σ, F σ ∂ν.toMeasure)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hmirror (h : ℕ) (_ : 2 * r ≤ h) (hh : h ≤ L) :
      (h : ℝ) ^ p * Shell.mirror ν X h ≤ (L : ℝ) ^ p * A := by
    have hmh := mirror_probability ν hX (fun σ => (hXu σ).1) (fun σ => (hXu σ).2) h
    rw [hmean] at hmh
    exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hh) hp)
      hmh (Shell.mirror_nonneg ..) (Real.rpow_nonneg hLf.le _)
  rw [hfree]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hLf p)
  calc
    _ ≤ C * ((r : ℝ) ^ p * prediction X r + (L : ℝ) ^ p * A) :=
      htr r ((le_max_right _ _).trans hr) L hL X hX hXdep _ (mul_nonneg (Real.rpow_nonneg hLf.le _) hA)
        hmirror
    _ ≤ C * ((r : ℝ) ^ p + (L : ℝ) ^ p * A) := by
      gcongr
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsmall
    _ = _ := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hLf.le]
      have hn := (Real.rpow_pos_of_pos hLf p).ne'
      field_simp
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
