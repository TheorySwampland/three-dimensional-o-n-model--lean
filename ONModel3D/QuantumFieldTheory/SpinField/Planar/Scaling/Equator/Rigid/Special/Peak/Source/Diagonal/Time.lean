module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Average a unit sensor translation and one full traversal of the
motion. The two regularizations converge jointly, including paths
where either one of them is kept at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

def duration : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure duration := by
  constructor
  simp [duration, Real.volume_Ioc]

abbrev SampleSpace := Point 2 × ℝ

def sampling : Measure SampleSpace := sensor.prod duration

instance : IsProbabilityMeasure sampling := by unfold sampling; infer_instance

def shiftBy (h : ℝ) (x : SampleSpace) := -(h • x.1)

def average (K : Kernel) (m : Point 2 → ℝ) (ε n h ρ : ℝ) :=
  amount sampling K m ε n ρ Prod.snd (shiftBy h)

theorem time_inside : ∀ᵐ u ∂duration, u ∈ Icc (0 : ℝ) 1 := by
  unfold duration
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact ⟨hu.1.le, hu.2⟩

theorem sampling_time : ∀ᵐ x ∂sampling, x.2 ∈ Icc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae time_inside

theorem shift_measurable (h : ℝ) : Measurable (shiftBy h) :=
  (measurable_fst.const_smul h).neg

theorem shift_zero : shiftBy 0 = 0 := by
  funext x
  simp [shiftBy]

theorem within_shift {δ h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ δ) :
    ∀ᵐ x ∂sampling, ‖shiftBy h x‖ ≤ δ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae sensor_inside] with x hx
  rw [shiftBy, norm_neg, norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_right h₀ hx).trans h₁

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n : ℝ}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r ρ : ι → ℝ}

theorem Representation.average_limit (h : Representation F d T ε C K m) (n : ℝ)
    (hr : Tendsto r l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 0)) (hb : ∀ᶠ i in l, 0 ≤ r i ∧ 0 ≤ ρ i) :
    Tendsto (fun i => average K m ε n (r i) (ρ i)) l (𝓝 (average K m ε n 0 0)) := by
  obtain ⟨H⟩ := window_bound n
  have ht (x : SampleSpace) : Tendsto (fun i => shiftBy (r i) x) l (𝓝 0) := by
    simpa only [zero_smul, neg_zero, shiftBy] using
      (hr.smul (tendsto_const_nhds (x := x.1))).neg
  unfold average
  rw [shift_zero]
  refine h.amount_limit H measurable_snd sampling_time (fun i => shift_measurable (r i)) ht hρ ?_
  filter_upwards [hb, hr.eventually_le_const H.gap, hρ.eventually_le_const zero_lt_one]
    with i hi hi' hi''
  exact ⟨⟨hi.2, hi''⟩, within_shift hi.1 hi'⟩

theorem Representation.probe_limit (h : Representation F d T ε C K m) (n : ℝ) :
    Tendsto (fun r => average K m ε n r 0) (𝓝[>] (0 : ℝ)) (𝓝 (average K m ε n 0 0)) :=
  h.average_limit n nhdsWithin_le_nhds tendsto_const_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ hi => ⟨le_of_lt hi, le_rfl⟩)

theorem Representation.regularization_limit (h : Representation F d T ε C K m) (n : ℝ) :
    Tendsto (fun ρ => average K m ε n 0 ρ) (𝓝[>] (0 : ℝ)) (𝓝 (average K m ε n 0 0)) :=
  h.average_limit n tendsto_const_nhds nhdsWithin_le_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ hi => ⟨le_rfl, le_of_lt hi⟩)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
