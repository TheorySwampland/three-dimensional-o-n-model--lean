module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Start

/-!
# A common cubic bound from the first wall and null closure

At each finite upper ratio take the largest weighted prediction on
the integer interval. If these maxima are unbounded, the selected
wall escapes every fixed starting interval. Dividing by the maximum
makes the resulting insertion magnetic-null while keeping its final
prediction exactly one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

/-- The cubic prediction of an uncalibrated template. -/
def cube (Δ B : ℝ) (z : Spacing → Spacing) (c : Part) (R : ℕ+) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 3 * prediction (template Δ B z R (polarization c)) k

/-- The constant is independent of the ratio. The threshold for the
integer template width need not be uniform in that ratio. -/
def BoundedCubes (Δ B : ℝ) (z : Spacing → Spacing) (c : Part) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ H : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
    16 * R.val ≤ k → k ≤ H * (16 * R.val) → cube Δ B z c R k ≤ A

namespace Family

variable {R : ℕ → ℕ+}

/-- A divergent sequence of cubic maxima has zero magnetic component
after division by its last-wall predictions. -/
theorem bounded_maxima_of_continuous (hf : Family ν Δ B z G c n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hg : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
      Function.Injective (withCenter y) → ContinuousAt (target G c l) y) (hcl : ClosedAt ν (magneticTests z) c 3)
    (hm : ∀ j k, 16 * (R j).val ≤ k → k ≤ n j →
      cube Δ B z c (R j) k ≤ cube Δ B z c (R j) (n j)) :
    ¬ Tendsto (fun j => cube Δ B z c (R j) (n j)) atTop atTop := by
  intro hu
  let w (j : ℕ) := cube Δ B z c (R j) (n j)
  have hp : ∀ᶠ j in atTop, 0 < w j := hu.eventually (eventually_gt_atTop 0)
  let Y := hf.localTrial.scale (fun j => (w j)⁻¹)
  have hv : Y.Presents ν z G 0 := by
    simpa only [zero_mul] using! hf.presents.scale_of_continuous hg hu.inv_tendsto_atTop
  have he (j k : ℕ) (hj : 0 < w j) :
      prediction (Y.X j) k = (w j)⁻¹ *
        ((n j : ℝ) ^ 3 * prediction (template Δ B z (R j) (polarization c)) k) := by
    simp only [Y, Local.scale, prediction_smul, abs_of_pos (inv_pos.mpr hj), hf.prediction_eq]
  have hY : Y.Degree 3 := by
    refine Y.degree_of_cube hf.grows zero_le_one ?_
    filter_upwards [hp] with j hj k hk hk'
    rw [he j k hj, mul_one]
    have hmax : cube Δ B z c (R j) k ≤ w j := hm j k hk hk'
    calc
      _ = (n j : ℝ) ^ 3 * ((w j)⁻¹ * cube Δ B z c (R j) k) := by unfold cube; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((inv_mul_le_iff₀ hj).mpr (by simpa only [mul_one] using hmax))
  have hzero := hcl _ hf.grows Y hY (hv.invisible hν hS h hf.grows)
  obtain ⟨j, hj, hj'⟩ := (hp.and (hzero.eventually_lt_const zero_lt_one)).exists
  have hone : prediction (Y.X j) (n j) = 1 :=
    (he j (n j) hj).trans (inv_mul_cancel₀ hj.ne')
  exact hj'.ne hone

theorem bounded_maxima (hf : Family ν Δ B z G c n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hcl : ClosedAt ν (magneticTests z) c 3)
    (hm : ∀ j k, 16 * (R j).val ≤ k → k ≤ n j →
      cube Δ B z c (R j) k ≤ cube Δ B z c (R j) (n j)) :
    ¬ Tendsto (fun j => cube Δ B z c (R j) (n j)) atTop atTop :=
  hf.bounded_maxima_of_continuous hν hS h (fun {_} l {_} hy => target_continuousAt hg c l hy)
    hcl hm

end Family

private theorem high_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (hc : PredictionComparison IsBoundedObservable) (hi : Shell.Initial Δ B z c)
    (hbad : ¬ BoundedCubes Δ B z c) (j : ℕ) :
    ∃ (R : ℕ+) (n : ℕ), (j + 1) * (16 * R.val) ≤ n ∧
      Approximates ν z G c 1 j n (trial Δ B z c (mesh n) R) (1 / ((j : ℝ) + 1)) ∧
      (j : ℝ) + 1 < cube Δ B z c R n ∧
      ∀ k, 16 * R.val ≤ k → k ≤ n → cube Δ B z c R k ≤ cube Δ B z c R n := by
  obtain ⟨L, hL, hwin⟩ := trial_window_of_single hν hS h hT c j
    (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  let D := max L (j + 1)
  obtain ⟨A, hA, hseg⟩ := hi.interval (ε := 0) le_rfl hc
    (show 0 < D from hL.trans_le (le_max_left _ _))
  unfold BoundedCubes at hbad
  push Not at hbad
  obtain ⟨H, hH⟩ := hbad (max A ((j : ℝ) + 1)) (hA.trans (le_max_left _ _))
  obtain ⟨R, ⟨k, hk, hk', he⟩, hR, htest⟩ := (hH.and_eventually (hseg.and (hwin H))).exists
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc (16 * R.val) (H * (16 * R.val)))
    (cube Δ B z c R) ⟨k, Finset.mem_Icc.mpr ⟨hk, hk'⟩⟩
  obtain ⟨hn, hn'⟩ := Finset.mem_Icc.mp hn
  have hlarge := he.trans_le (hmax k (Finset.mem_Icc.mpr ⟨hk, hk'⟩))
  have hD : D * (16 * R.val) ≤ n := by
    by_contra! hlt
    apply (lt_of_le_of_lt (le_max_left _ _) hlarge).not_ge
    simpa only [cube, Real.rpow_zero, one_mul] using! hR.bound n hn hlt.le
  exact ⟨R, n, (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hD,
    htest n ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hD) hn',
    (le_max_right _ _).trans_lt hlarge, fun k hk hk' =>
      hmax k (Finset.mem_Icc.mpr ⟨hk, hk'.trans hn'⟩)⟩

/-- First-wall control and magnetic null closure already give a single
cubic bound on all finite template intervals. -/
theorem boundedCubes_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (hc : PredictionComparison IsBoundedObservable) (hi : Shell.Initial Δ B z c)
    (hcl : ClosedAt ν (magneticTests z) c 3) : BoundedCubes Δ B z c := by
  by_contra hbad
  choose R n hn he hu hm using high_wall hν hS h hT hc hi hbad
  have hf : Family ν Δ B z G c n R := ⟨hn, he⟩
  exact hf.bounded_maxima_of_continuous hν hS h (hT.continuous c) hcl hm
    (tendsto_atTop_mono (fun j => (lt_add_one _).le.trans (hu j).le)
      tendsto_natCast_atTop_atTop)

theorem boundedCubes_of_closure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (hc : PredictionComparison IsBoundedObservable) (hi : Shell.Initial Δ B z c)
    (hcl : ClosedAt ν (magneticTests z) c 3) : BoundedCubes Δ B z c :=
  boundedCubes_of_single hν hS h (Single.of_tensor h hT) hc hi hcl


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
