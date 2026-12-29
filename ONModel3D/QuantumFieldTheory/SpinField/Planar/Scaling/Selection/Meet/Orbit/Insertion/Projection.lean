module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! A separation estimate for one conditional mean controls the
product with every square-integrable test on the remote record.
The test may depend on the extra observed outputs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {F G : Ω → ℝ} {p r s : ℝ≥0∞}

theorem moment_congr (h : F =ᵐ[μ] G) (p : ℝ≥0∞) : lpNorm F p μ = lpNorm G p μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

theorem moment_holder [ENNReal.HolderTriple p r s] (hf : MemLp F p μ) (hg : MemLp G r μ) :
    lpNorm (F * G) s μ ≤ lpNorm F p μ * lpNorm G r μ := by
  have h : eLpNorm (F * G) s μ ≤ eLpNorm F p μ * eLpNorm G r μ :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

theorem moment_condExp (hf : MemLp F p μ) (hp : 1 ≤ p) (u : MeasurableSpace Ω) :
    lpNorm (μ[F | u]) p μ ≤ lpNorm F p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm _ hp)

theorem moment_map {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : Ω → X}
    (hu : MeasurePreserving u μ ν) {f : X → ℝ} (hf : AEStronglyMeasurable f ν)
    (p : ℝ≥0∞) : lpNorm (f ∘ u) p μ = lpNorm f p ν :=
  congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf hu)

variable [IsProbabilityMeasure μ] {u v w : MeasurableSpace Ω}

theorem factor_cost (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) (hu : u ≤ v)
    (hv : v ≤ w) (hw : w ≤ m) (hG : AEStronglyMeasurable[w] G μ) :
    lpNorm (μ[F*G | v] - μ[F | u] * μ[G | v]) 1 μ ≤
      lpNorm (μ[F | w] - μ[F | u]) 2 μ * lpNorm G 2 μ := by
  have h₁ : MemLp (μ[F | w]) 2 μ := hf.condExp (by norm_num)
  have h₂ : MemLp (μ[F | u]) 2 μ := hf.condExp (by norm_num)
  have he : μ[(μ[F | w] - μ[F | u]) * G | v] =ᵐ[μ]
      μ[F*G | v] - μ[F | u] * μ[G | v] := by
    rw [sub_mul]
    refine (condExp_sub (h₁.integrable_mul hg) (h₂.integrable_mul hg) v).trans ?_
    refine EventuallyEq.sub ?_ (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp.mono hu) (h₂.integrable_mul hg) (hg.integrable (by norm_num)))
    refine (condExp_congr_ae (condExp_mul_of_aestronglyMeasurable_right hG
      (hf.integrable_mul hg) (hf.integrable (by norm_num))).symm).trans ?_
    exact condExp_condExp_of_le hv hw
  rw [← moment_congr he]
  exact (moment_condExp (memLp_one_iff_integrable.mpr
    ((h₁.sub h₂).integrable_mul hg)) le_rfl v).trans (moment_holder (h₁.sub h₂) hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
