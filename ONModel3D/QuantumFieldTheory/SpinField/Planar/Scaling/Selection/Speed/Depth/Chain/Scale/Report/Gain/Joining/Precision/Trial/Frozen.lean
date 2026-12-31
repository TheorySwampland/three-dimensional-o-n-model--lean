module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Spatial

/-! At a fixed observation depth freeze the corrected rules at
their limiting values. Each resulting cylinder depends on a fixed
finite set of leaves, even when the trial domain grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Growth MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent group)
open Carrier.Balance (batch)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m N : ℕ} {ι : Type} {l : Filter ι}
    {K : ℕ → Word B m → Law B} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def frozen (K : ℕ → Word B m → Law B) (g : Word B N → ℝ) :
    ∀ i : ℕ, Word B (window m N i) → ℝ
  | 0 => g
  | k+1 => fun x => (batch (stack K 0 k) (group B N (extent m k) x)).mean g

theorem frozen_bound {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) (i : ℕ)
    (x : Word B (window m N i)) : |frozen K g i x| ≤ 1 := by
  cases i with
  | zero => exact hg _
  | succ k => exact Law.abs_mean_bound _ hg

theorem frozen_limit {e : ι → Growth.Experiment B m} (h : Prepared l e K)
    (g : Word B N → ℝ) (i : ℕ) (x : Word B (window m N i)) :
    Tendsto (fun j => baseRead (e j) g i x) l (𝓝 (frozen K g i x)) := by
  cases i with
  | zero => exact tendsto_const_nhds
  | succ k => exact h.test_limit 0 k (group B N (extent m k) x) g

omit [Fintype U] in
theorem sample_sub (e : Growth.Experiment B m) (i : ℕ) (S : Finset Site)
    (f g : (↥S → B) → ℝ) :
    sample e i S f - sample e i S g = sample e i S (f-g) := by
  simp only [sample,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem sample_bound (a : Private.Volume ν B U m) (i : ℕ) {S : Finset Site}
    {f : (↥S → B) → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    ‖sample a.experiment i S f‖ ≤ C := by
  let : IsProbabilityMeasure (a.tilt.weight a.base).law := a.weight_prob
  rw [sample_eq]
  refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun x => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs]
  exact hf _

theorem frozen_sample {a : ι → Private.Volume ν B U m}
    (h : Prepared l (fun j => (a j).experiment) K)
    {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) (i : ℕ) :
    Tendsto (fun j => sample (a j).experiment i (box N) g -
      sample (a j).experiment 0 (box (window m N i)) (frozen K g i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hx : ∀ᶠ j in l, ∀ x, dist (baseRead (a j).experiment g i x)
      (frozen K g i x) < ε/2 :=
    eventually_all.mpr fun x => Metric.tendsto_nhds.mp (frozen_limit h g i x) _ (half_pos hε)
  filter_upwards [eventually_fold h i hg,hx] with j hj hx'
  rw [hj,dist_zero_right,sample_sub]
  refine (sample_bound (a j) 0 (C := ε/2) ?_).trans_lt (half_lt_self hε)
  intro z
  rw [Pi.sub_apply,← Real.dist_eq]
  exact (hx' z).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
