module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess

/-! The shell transfer charges the full-state error at every mirror,
and charges the free mean only at the inner radius. An exponent four
leaves one power of the ratio after changing the thermal unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open Stress.Fixed.Shell (prediction_resample)

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < C) (ht : 0 < t) (hr : 2*t ≤ r)
    (herr : 0 ≤ ε) (hD : 0 ≤ D)
    (hf : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (hb : ∀ σ, |Z σ| ≤ D)
    (he : gibbsAverage (box (t-1)) Y = gibbsAverage (box (t-1)) X)
    (hclose : (∫ σ, (Y σ - Z σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2)
    (htr : ∀ F, IsBoundedObservable F → DependsOn F (box t : Set Site) →
      ∀ A : ℝ, 0 ≤ A → (∀ k : ℕ, 2*t ≤ k → k ≤ r → (k : ℝ) ^ 4 * mirror ν F k ≤ A) →
        (r : ℝ) ^ 4 * prediction F r ≤ C * ((t : ℝ) ^ 4 * prediction F t + A)) :
    Approx X r (C * (((t : ℝ) / r) ^ 4 * prediction X t + ε)) D := by
  let Ω := box (t-1)
  let W := gibbsAverage Ω X
  let G : Probe := fun σ => clip D (W σ)
  have hw := hf.gibbsAverage Ω
  have hg : IsBoundedObservable G := bounded_clip hD hw.1
  have hw' := wall_dependsOn ht hf.1 hs
  have hloc : DependsOn W (box t : Set Site) :=
    hw'.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hg' : DependsOn G (box t : Set Site) := fun _ _ h => congrArg (clip D) (hloc h)
  have hwg := hw.sub hg
  have hs' : DependsOn (W - G) (box t : Set Site) :=
    fun _ _ h => congrArg₂ (· - ·) (hloc h) (hg' h)
  have hmir := mirror_le hν hwg herr ((clipped_square hν hw hY hZ hD hb he).trans hclose)
  have hbound : prediction (W - G) t ≤ prediction X t := by
    rw [prediction_wall hf.1]
    refine (prediction_le_integral ht hwg.1 (hwg.integrable _)).trans ?_
    refine integral_mono (hwg.integrable _).abs (hw.integrable _).abs fun σ => ?_
    change |W σ - clip D (W σ)| ≤ |W σ|
    rw [Prediction.clip_gap hD]
    exact max_le (abs_nonneg _) (sub_le_self _ hD)
  have ht' := htr _ hwg hs' ((r : ℝ)^4 * ε) (by positivity)
    (fun k _ hk => (mul_le_mul_of_nonneg_left (hmir k) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _) herr))
  have hsub : gibbsAverage Ω (X - G) = W - G := by
    funext σ
    have hh : DependsOn G (cubeWall t : Set Site) := fun _ _ h => congrArg (clip D) (hw' h)
    change gibbsAverage Ω (X - G) σ = gibbsAverage Ω X σ - G σ
    rw [← Trim.update_wall hg hh σ]
    exact integral_sub' (hf.integrable _) (hg.integrable _)
  refine ⟨G,hg.1,hg'.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega : t ≤ r))),
    fun _ => clip_bound hD _,?_⟩
  rw [← prediction_resample (hf.sub hg) (by omega : t-1 < r), hsub]
  have hr' : 0 < (r : ℝ)^4 := pow_pos (Nat.cast_pos.mpr (by omega)) _
  apply le_of_mul_le_mul_left _ hr'
  refine ht'.trans ?_
  rw [mul_left_comm ((r : ℝ)^4) C, mul_add ((r : ℝ)^4), ← mul_assoc ((r : ℝ)^4),
    div_pow, mul_div_cancel₀ _ hr'.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hbound (by positivity)) le_rfl) hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
