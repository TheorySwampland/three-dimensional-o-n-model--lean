module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Result

/-! Uniform prediction along each nonzero magnetic cluster law.
The record is chosen from the law alone, before any realizing sequence
or units are chosen. No uniqueness or dilation covariance is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cluster

open Critical NonGaussian Filter MeasureTheory Scaling
open Stress.Fixed Stress.Fixed.Construction.Displacement
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {η L : ℝ} {b : ℕ → Cut}

private theorem scale (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (ha : a.val ≤ 1) :
    1 / Fold.scale ν (3 * Panel.radius a) ≤ Critical.amplitude ν (meshRadius a) := by
  have hr : meshRadius a ≤ 3 * Panel.radius a := by
    rw [meshRadius_eq_floor ha,Panel.radius]
    have := Nat.floor_le_ceil a.val⁻¹
    omega
  have hp := Threshold.boxSum_pos hν (meshRadius a)
  have hq := Threshold.boxSum_mono hν (hr.trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)))
  rw [one_div,Critical.amplitude]
  exact inv_anti₀ (Real.sqrt_pos.mpr
    (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos a)) _) hp))
    (Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hr) 3) hq hp.le (by positivity)))

theorem pairing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) (3/2+η) L n)
    (hs : Recovery.Layer.ThreeStep hν) (hb : Generates μ b)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      ∀ Y : Ω → ℝ, Gap.Report.Test Y 1 →
        DependsOn Y (axisReflection 0 0 '' (location (a i) ⁻¹' cube)) →
      ∀ X : Ω → ℝ, Measurable X → DependsOn X (location (a i) ⁻¹' cube) →
        (∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) →
          |∫ σ, Y σ * residual ν b j (fun τ => (z (a i)).val • S (a i) τ) X σ
            ∂ν.toMeasure| < d := by
  obtain ⟨w,A,B,hA,hB,he,hw⟩ := extension hν hS ha h hμ
  have hn := Smooth.net_of_bound hν hS (z := w) (by linarith only [hη] : 1 ≤ 3/2+η)
    hL hg hA (hw.mono fun _ ht => ht.1)
  have hp : Prediction.Approximation ν w := by
    refine Compression.of_regular hν hη hL hg hB ?_ hs.shield
    filter_upwards [hw,tendsto_spacing_zero.eventually_le_const zero_lt_one] with t ht ht'
    exact (scale hν t ht').trans ht.2
  have hl : Tendsto (fun i => law ν S w (a i)) atTop (𝓝 μ) := by
    refine h.congr' ?_
    filter_upwards [he] with i hi
    simp only [law,hi]
  have hpair := Prediction.pairing hS (Ratio.tendsto_atBot_of_vanishing ha) hl hb hn hp hd
  filter_upwards [hpair] with j hj
  filter_upwards [hj,he] with i hi hi'
  rwa [← hi']

/-- One record for every sequence realizing the same cluster law,
with the supremum over local readings taken before either limit. -/
theorem mirror (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) (3/2+η) L n)
    (hs : Recovery.Layer.ThreeStep hν) (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ b : ℕ → Cut, Generates μ b ∧ ∀ (z : Spacing → Spacing) (a : ℕ → Spacing),
      Vanishing a → Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ) →
      ∀ d : ℝ, 0 < d → ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      ∀ X : Ω → ℝ, Measurable X → DependsOn X (location (a i) ⁻¹' cube) →
        (∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) →
          let Y := residual ν b j (fun σ => (z (a i)).val • S (a i) σ) X
          |∫ σ, Y (σ ∘ axisReflection 0 0) * Y σ ∂ν.toMeasure| < d := by
  obtain ⟨b,hb⟩ := generates μ
  refine ⟨b,hb,fun z a ha h d hd => ?_⟩
  filter_upwards [pairing hν hS hη hL hg hs hb ha h hμ hd] with j hj
  filter_upwards [hj] with i hi X hX hx hX' Y
  have hF := (lattice_scaled hS z (a i)).1
  have hm : Gap.Report.Test (Cell.reflected Y) 1 :=
    ⟨Cell.measurable_reflected (Cell.measurable_residual ν b j hF hX),
      fun _ => Cell.abs_residual ν b j _ hX' _⟩
  exact hi _ hm (Cell.depends_reflected (Cell.depends_lattice ν b j hS z (a i)
    (fun k => (hb.1 k).1) hx)) X hX hx hX'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cluster
