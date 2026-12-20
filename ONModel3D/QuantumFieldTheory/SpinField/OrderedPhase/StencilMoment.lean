module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Transfer a second moment limit from a lattice stencil to a sampled
test along the same sequence. The error bound may start at any index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G : ℕ → Ω → ℝ} {L : ℝ}

/-- Second moments have the same limit if the root mean square error vanishes. -/
theorem tendsto_integral_sq_of_lpNorm_sub
    (hF : ∀ n, MemLp (F n) 2 μ) (hG : ∀ n, MemLp (G n) 2 μ)
    (hd : Tendsto (fun n => lpNorm (F n - G n) 2 μ) atTop (𝓝 0))
    (hL : Tendsto (fun n => ∫ ω, F n ω ^ 2 ∂μ) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ ω, G n ω ^ 2 ∂μ) atTop (𝓝 L) := by
  have hs (f : Ω → ℝ) (hf : MemLp f 2 μ) :
      lpNorm f 2 μ = √(∫ ω, f ω ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [← Real.sqrt_eq_rpow]
  have ht : Tendsto (fun n => lpNorm (F n) 2 μ) atTop (𝓝 (√L)) :=
    hL.sqrt.congr fun n => (hs _ (hF n)).symm
  have hu : Tendsto (fun n => lpNorm (G n) 2 μ) atTop (𝓝 (√L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto _ _ (𝓝 (√L)) from by simpa only [sub_zero] using ht.sub hd)
      (show Tendsto _ _ (𝓝 (√L)) from by simpa only [add_zero] using ht.add hd) ?_ ?_
    · exact fun n => sub_le_iff_le_add.mpr
        (lpNorm_le_lpNorm_add_lpNorm_sub' (hG n) (by norm_num))
    · exact fun n => lpNorm_le_lpNorm_add_lpNorm_sub (hF n) (by norm_num)
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun _ => integral_nonneg fun _ => sq_nonneg _
  have ht' := hu.pow 2
  rw [Real.sq_sqrt hL0] at ht'
  exact ht'.congr fun n => by rw [hs _ (hG n),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem tendsto_integral_sq_of_uniform_error
    [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} (hF : ∀ n, Continuous (F n)) (hG : ∀ n, Continuous (G n))
    (hfg : ∀ᶠ n in atTop, ∀ ω, |F n ω - G n ω| ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hL : Tendsto (fun n => ∫ ω, F n ω ^ 2 ∂μ) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ ω, G n ω ^ 2 ∂μ) atTop (𝓝 L) := by
  refine tendsto_integral_sq_of_lpNorm_sub
    (fun n => (hF n).memLp_of_hasCompactSupport (.of_compactSpace _))
    (fun n => (hG n).memLp_of_hasCompactSupport (.of_compactSpace _)) ?_ hL
  have hd : Tendsto (fun n => |δ n|) atTop (𝓝 0) := by simpa using hδ.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => lpNorm_nonneg) ?_
  filter_upwards [hfg] with n hn
  have hb : lpNorm (F n - G n) 2 μ ≤ lpNorm (fun _ => δ n) 2 μ :=
    lpNorm_mono_real (memLp_const _) hn
  simpa [lpNorm_const' (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num),
    Real.norm_eq_abs] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
