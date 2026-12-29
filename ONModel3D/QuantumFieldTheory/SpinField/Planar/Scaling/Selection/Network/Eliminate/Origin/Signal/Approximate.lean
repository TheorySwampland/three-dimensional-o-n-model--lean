module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Approximate.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Approximate.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Small changes in the exterior signal coefficients preserve both the
wall pairing and the free-law norm, uniformly over the noisy tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open Stress.Fixed.Gap.Report
  (Test average average_bounded average_support signal signal_continuous smooth smooth_test window)
open Equator.Rigid (axialUnit)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

/-- Coefficient approximation gives uniform signed-pairing and quadratic
errors after smoothing the actual lattice signal. -/
theorem approximate {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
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
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ R)
    (noise : ProbabilityMeasure ℝ) (hn : noise.toMeasure ≪ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
      let H := average 256 (s i) noise (u i) w - average 256 (s i) noise (v i) w
      |∫ σ, (X i).val σ * H σ ∂ν.toMeasure| ≤ ε ∧ Cube.l2 ν.toMeasure H ≤ ε := by
  obtain ⟨τ, hτ, C, D, hC, hD, hMom⟩ :=
    scaled_moments hν hS hp ha hl hr X hx s u v hclose hwindow
  let P (i : ℕ) := gibbsAverage (box (r i - 1)) (X i).val
  let Y (i : ℕ) := signal 256 (s i) (u i)
  let Z (i : ℕ) := signal 256 (s i) (v i)
  have hY (i : ℕ) : Continuous (Y i) := signal_continuous _ _ _
  have hZ (i : ℕ) : Continuous (Z i) := signal_continuous _ _ _
  have hM₁ : ∀ᶠ i in atTop,
      (∫ σ, |P i σ| * (1 + ‖(τ i : ℝ) • (Y i σ - Z i σ)‖ ^ 2) ∂ν.toMeasure) ≤ C :=
    hMom.mono fun _ hi => hi.1
  have hM₂ : ∀ᶠ i in atTop,
      (∫ σ, |(1 : ℝ)| * (1 + ‖(τ i : ℝ) • (Y i σ - Z i σ)‖ ^ 2) ∂ν.toMeasure) ≤ D :=
    hMom.mono fun _ hi => by simpa only [abs_one, one_mul] using hi.2
  have hfirst := weighted_small hn (P := P) (fun i => (X i).property.1.gibbsAverage _)
    hY hZ hτ hC hM₁ hε
  have hsecond := weighted_small hn (P := fun _ _ => 1)
    (fun _ => .of_continuous continuous_const) hY hZ hτ hD hM₂ (show 0 < ε ^ 2 / 2 by positivity)
  filter_upwards [hfirst, hsecond, hwindow] with i hi hq hs w hw
  let U := average 256 (s i) noise (u i) w
  let V := average 256 (s i) noise (v i) w
  let H : Observable := U - V
  have hU : IsBoundedObservable U := average_bounded _ _ _ _ hw
  have hV : IsBoundedObservable V := average_bounded _ _ _ _ hw
  have hH : IsBoundedObservable H := hU.sub hV
  have hdep : (window 256 (s i) : Set Site) ⊆ {x | x ∉ box (r i - 1)} := by
    intro x hx' hb
    exact (hs x hx').1 (Cut.box_subset (by omega) hb)
  have hext : DependsOn H {x | x ∉ box (r i - 1)} := by
    intro σ ξ h
    exact congrArg₂ (· - ·) ((average_support 256 (s i) noise (u i) w).mono hdep h)
      ((average_support 256 (s i) noise (v i) w).mono hdep h)
  change |∫ σ, (X i).val σ * H σ ∂ν.toMeasure| ≤ ε ∧ Cube.l2 ν.toMeasure H ≤ ε
  constructor
  · change |Gap.pairing ν (X i).val H| ≤ ε
    rw [Gap.pairing_wall hν (X i).property.1 hH hext]
    refine abs_integral_le_integral_abs.trans ?_
    simp only [abs_mul]
    exact hi w hw
  · have hAbs (σ : Ω) : |H σ| ≤ 2 := by
      change |smooth noise w (Y i σ) - smooth noise w (Z i σ)| ≤ 2
      exact (abs_sub _ _).trans
        ((add_le_add ((smooth_test noise hw).2 _) ((smooth_test noise hw).2 _)).trans_eq (by norm_num))
    have hq' : (∫ σ, |smooth noise w (Y i σ) - smooth noise w (Z i σ)| ∂ν.toMeasure) ≤
        ε ^ 2 / 2 := by
      simpa only [abs_one, one_mul] using hq w hw
    change (∫ σ, |H σ| ∂ν.toMeasure) ≤ ε ^ 2 / 2 at hq'
    have hsq : Integrable (fun σ => (H σ) ^ 2) ν.toMeasure := by
      simpa only [Pi.mul_apply, pow_two] using (hH.mul hH).integrable ν
    unfold Cube.l2
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hε.le)
    calc
      _ ≤ ∫ σ, 2 * |H σ| ∂ν.toMeasure :=
        integral_mono hsq ((hH.integrable ν).abs.const_mul 2) fun σ => by
          rw [← sq_abs (H σ), sq]
          exact mul_le_mul_of_nonneg_right (hAbs σ) (abs_nonneg _)
      _ = 2 * (∫ σ, |H σ| ∂ν.toMeasure) := integral_const_mul _ _
      _ ≤ ε ^ 2 := by linarith only [hq']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
