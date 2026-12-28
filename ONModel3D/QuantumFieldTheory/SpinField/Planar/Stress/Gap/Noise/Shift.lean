module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation continuity for the prescribed product noise

All bounded tests against translated noise have a common modulus
controlled by a single orbit in `L¹`. This uses absolute continuity
of the one-dimensional noise and no bound on its density.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

theorem noiseLaw_ac (hn : noise.toMeasure ≪ volume) (m : ℕ) :
    noiseLaw noise m ≪ volume := by
  induction m with
  | zero =>
    rw [noiseLaw, Measure.pi_of_empty _ 0, Measure.volume_pi_eq_dirac 0]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have h₁ : MeasurePreserving e (noiseLaw noise (m+1))
        (noise.toMeasure.prod (noiseLaw noise m)) :=
      measurePreserving_piFinSuccAbove (fun _ => noise.toMeasure) _
    have h₂ : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have h := (hn.prod ih).map e.symm.measurable
    rw [(h₁.symm e).map_eq, (h₂.symm e).map_eq] at h
    exact h

abbrev Density (m : ℕ) := Lp ℝ 1 (volume : Measure (Fin m → ℝ))

def shiftDensity (D : Density m) (x : Fin m → ℝ) : Density m :=
  Lp.compMeasurePreserving (fun y => y - x) (measurePreserving_sub_right volume x) D

theorem continuous_shiftDensity (D : Density m) : Continuous (shiftDensity D) := by
  let g : (Fin m → ℝ) → C(Fin m → ℝ, Fin m → ℝ) :=
    fun v => ⟨fun y => y - v, continuous_id.sub continuous_const⟩
  have h : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.sub continuous_fst)
  exact (continuous_const (y := D)).compMeasurePreservingLp h
    (fun v => measurePreserving_sub_right volume v) (by simp)

def baseDensity (noise : ProbabilityMeasure ℝ) (m : ℕ) : Density m :=
  Integrable.toL1 (fun x => ((noiseLaw noise m).rnDeriv volume x).toReal)
    Measure.integrable_toReal_rnDeriv

theorem smooth_eq (hn : noise.toMeasure ≪ volume) (w : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) :
    smooth noise w v = ∫ x, w x * shiftDensity (baseDensity noise m) v x := by
  rw [smooth, ← integral_toReal_rnDeriv_mul (noiseLaw_ac hn m)]
  have h₁ : ∀ᵐ x ∂volume, shiftDensity (baseDensity noise m) v x =
      ((noiseLaw noise m).rnDeriv volume (x - v)).toReal := by
    have h := measurePreserving_sub_right volume v
    have hf : ∀ᵐ x ∂volume,
        baseDensity noise m x = ((noiseLaw noise m).rnDeriv volume x).toReal :=
      Integrable.coeFn_toL1 Measure.integrable_toReal_rnDeriv
    exact (Lp.coeFn_compMeasurePreserving _ h).trans (h.quasiMeasurePreserving.ae hf)
  have he := integral_add_right_eq_self (μ := volume)
    (fun x => w x * ((noiseLaw noise m).rnDeriv volume (x - v)).toReal) v
  simp only [add_sub_cancel_right] at he
  simp_rw [mul_comm _ (w _)]
  exact he.trans (integral_congr_ae
    (h₁.mono fun x hx => congrArg (w x * ·) hx.symm))

theorem smooth_dist (hn : noise.toMeasure ≪ volume) (hw : Test w 1) (v u : Fin m → ℝ) :
    dist (smooth noise w v) (smooth noise w u) ≤
      dist (shiftDensity (baseDensity noise m) v) (shiftDensity (baseDensity noise m) u) := by
  let D := shiftDensity (baseDensity noise m)
  have h (v : Fin m → ℝ) : Integrable (fun x => w x * D v x) volume :=
    (L1.integrable_coeFn _).bdd_mul hw.1.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hw.2 x))
  rw [Real.dist_eq, smooth_eq hn, smooth_eq hn, ← integral_sub (h v) (h u),
    dist_eq_norm, L1.norm_eq_integral_norm]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((h v).sub (h u)).abs (L1.integrable_coeFn _).norm ?_)
  filter_upwards [Lp.coeFn_sub (D v) (D u)] with x hx
  change |w x * D v x - w x * D u x| ≤ ‖(D v - D u : Density m) x‖
  rw [hx, Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw.2 x)

theorem continuous_smooth (hn : noise.toMeasure ≪ volume) (hw : Test w 1) :
    Continuous (smooth noise w) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro d hd
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp
    ((continuous_shiftDensity (baseDensity noise m)).continuousAt (x := x)) d hd
  exact ⟨r, hr, fun y hy => (smooth_dist hn hw _ _).trans_lt (h hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
