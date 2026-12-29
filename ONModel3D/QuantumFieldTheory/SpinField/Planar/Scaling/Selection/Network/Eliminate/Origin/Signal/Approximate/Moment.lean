module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Diagonal

/-! A slowly increasing factor turns small coefficient errors into
uniformly controlled signals for both measures. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open Stress.Fixed.Gap.Report (momentWeight signal signal_continuous window)
open Equator.Rigid (axialUnit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

private theorem signal_difference {m : ℕ} (A s : ℕ) (b : ℝ)
    (u v : Fin m → Site → SpinSpace 2) (σ : Ω) :
    signal A s (fun j x => b • (u j x - v j x)) σ =
      b • (signal A s u σ - signal A s v σ) := by
  funext j
  simp only [signal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, real_inner_smul_left,
    inner_sub_left, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

/-- The discrepancy admits a scale tending to infinity for which
the weighted and unweighted quadratic moments remain bounded. -/
theorem scaled_moments {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R M : ℝ} {m : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (s : ℕ → ℕ) (u v : ℕ → Fin m → Site → SpinSpace 2)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j x, x ∈ window 256 (s i) →
      ‖u i j x - v i j x‖ ≤ ε * ((a i).val ^ 3 * (axialUnit hν (a i)).val))
    (hwindow : ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i),
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ R) :
    ∃ (τ : ℕ → ℕ), Tendsto τ atTop atTop ∧
      ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ i in atTop,
        let Z (σ : Ω) := (τ i : ℝ) • (signal 256 (s i) (u i) σ - signal 256 (s i) (v i) σ)
        (∫ σ, |gibbsAverage (box (r i - 1)) (X i).val σ| * (1 + ‖Z σ‖ ^ 2)
          ∂ν.toMeasure) ≤ C ∧
        (∫ σ, (1 + ‖Z σ‖ ^ 2) ∂ν.toMeasure) ≤ D := by
  let g (i : ℕ) := (a i).val ^ 3 * (axialUnit hν (a i)).val
  let P (n i : ℕ) : Prop := ∀ j x, x ∈ window 256 (s i) →
    ‖u i j x - v i j x‖ ≤ ((n : ℝ) + 1)⁻¹ * g i
  have hP (n : ℕ) : ∀ᶠ i in atTop, P n i := hclose _ (by positivity)
  obtain ⟨t, ht, hgood⟩ := Construction.Recovery.slow_index hP
  let τ (i : ℕ) := t i + 1
  have hτ : Tendsto τ atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ (t i)) ht
  let d (i : ℕ) (j : Fin m) (x : Site) := (τ i : ℝ) • (u i j x - v i j x)
  have hd : ∀ᶠ i in atTop, ∀ j x, x ∈ window 256 (s i) → ‖d i j x‖ ≤ 1 * g i := by
    filter_upwards [hgood] with i hi j x hx'
    have hpos : 0 < (t i : ℝ) + 1 := by positivity
    simp only [d, τ, Nat.cast_add, Nat.cast_one, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    refine (mul_le_mul_of_nonneg_left (hi j x hx') hpos.le).trans_eq ?_
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne']
  obtain ⟨hW, hU⟩ := pressure hν hS hp ha hl hr X hx d s hd hwindow
  have hY (i : ℕ) : Continuous (signal 256 (s i) (d i)) := signal_continuous _ _ _
  obtain ⟨C, hC, hc⟩ := hW.moment (fun i => (X i).property.1.gibbsAverage _) hY
  obtain ⟨D, hD, hm⟩ := hU.moment (fun _ => .of_continuous continuous_const) hY
  refine ⟨τ, hτ, C, D, hC, hD, ?_⟩
  filter_upwards [hc, hm] with i hi hj
  have he (σ : Ω) : signal 256 (s i) (d i) σ =
      (τ i : ℝ) • (signal 256 (s i) (u i) σ - signal 256 (s i) (v i) σ) :=
    signal_difference 256 (s i) (τ i : ℝ) (u i) (v i) σ
  exact ⟨by simpa only [momentWeight, he] using hi,
    by simpa only [momentWeight, he, abs_one, one_mul] using hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
