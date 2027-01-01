module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder.Fixed

/-! The normalization cancels once. Uniform errors in fixed finite tests do not acquire the volume of the tilted region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder

open Finset Filter Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent group)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Calibration (Adjustment)
open Translation (Tilt Positive)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M N : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ F H : ℝ} {R : Adjustment A E m r}
    {cap : Experiment.Capacity hc F δ H} {p : Law A}
    {ι : Type} {l : Filter ι}
    (e : Experiment.Installed cap R p β M l)

local notation "L" => (fun i => rule (e.series.interior i) 0)
open Reflect.Readout (expect)
open Translation (weight weighted weight_support)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt (Word A m)} {s : ℝ} (J : Word A m → Law A)

def mean (T : Tilt (Word A m)) (s : ℝ) (J : Word A m → Law A) (g : Word A N → ℝ) :=
  (T.mean ∅ (response J id g) s).re

theorem integrable (g : Word A N → ℝ) :
    Integrable (Translation.weight T s * response J id g) T.base.toMeasure := by
  apply Carrier.Spin.word_integrable (V := box N ∪ T.zone)
  intro w y h
  exact congrArg₂ (· * ·) (weight_support T s (fun i hi => h _ (mem_union_right _ hi)))
    (response_local (J := J) (b := id) g (fun i hi => h _ (mem_union_left _ hi)))

theorem contract (hT : Positive T s) {g f : Word A N → ℝ} {ε : ℝ}
    (he : ∀ x, |g x - f x| ≤ ε) :
    |mean T s J g - mean T s J f| ≤ ε := by
  have hp := hT.partition T.base
  have hw := Carrier.Spin.word_integrable (weight_support T s) T.base.toMeasure
  rw [mean,mean,hT.mean,hT.mean,weighted,weighted,← sub_div,abs_div,abs_of_pos hp,
    div_le_iff₀ hp]
  simp only [Reflect.Readout.expect]
  rw [← integral_sub (integrable J g) (integrable J f),
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((integrable J g).sub
    (integrable J f)).abs (hw.const_mul ε) fun w => ?_)
  change |Translation.weight T s w * response J id g w - Translation.weight T s w * response J id f w| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (hT.pos _),mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (hT.pos _).le
  let P := Law.array fun i : ↥(box N) => J (w i.val)
  change |P.mean g - P.mean f| ≤ ε
  rw [← Law.mean_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x, P.mass x * ε := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_of_pos (P.positive _)]
      exact mul_le_mul_of_nonneg_left (he x) (P.positive x).le
    _ = ε := by rw [← sum_mul,Law.total,one_mul]

theorem close {T : ι → Tilt (Word A m)} (hp : ∀ᶠ j in l, Positive (T j) s)
    (i : ℕ) (g : Word A N → ℝ) :
    Tendsto (fun j => chart (T j) s J id L i g - mean (T j) s J (read (e.rules j) g i))
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : ∀ᶠ j in l, ∀ x, dist (read (e.rules j) g i x) (frozen L g i x) < ε/2 :=
    eventually_all.mpr fun x => Metric.tendsto_nhds.mp (limit e g i x) _ (half_pos hε)
  filter_upwards [hp,hu] with j hj h
  rw [dist_zero_right,Real.norm_eq_abs,abs_sub_comm]
  exact (contract J hj (g := read (e.rules j) g i) (f := frozen L g i)
    (fun x => (Real.dist_eq _ _).symm.trans_le (h x).le)).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder
end
