module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Sampling
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Scale

/-! The logarithm of the intermediate box average can be sampled at
a marked site with vanishing error, continuity/quenched.md, lines 82–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA
open Periodic (cube cube_nonempty)
open scoped Topology Classical

theorem abs_log_le_of_mem_Icc {b B u : ℝ} (hb : 0 < b) (hu : u ∈ Set.Icc b B) :
    |Real.log u| ≤ |Real.log b| + |Real.log B| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_trans ?_ (Real.log_le_log hb hu.1)
    exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans (neg_abs_le _)
  · exact (Real.log_le_log (hb.trans_le hu.1) hu.2).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

namespace Perturbation

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {r a : ℕ} {s b B : ℝ} {W : Spin N → ℝ}

def sample (β : ℝ) (π : Site →+ T) (s x : ℝ) (j : Fin 3)
    (F : SpinConfiguration N → ℝ) : ℝ :=
  (∑ ω, mass s P.c ω * (if ω 0 = some j then
    ∫ η, F (extendPeriod π η) ∂(P.law β π s x ω).toMeasure else 0)) / s

theorem abs_sample_log_boxMean_le (β : ℝ) (π : Site →+ T) (x : ℝ)
    (hs : Valid s P.c) (hs' : 0 < s) (j : Fin 3) (hW : Continuous W) (hb : 0 < b)
    (hw : ∀ v, W v ∈ Set.Icc b B) (hr : r ≤ a) (hπ : Set.InjOn π (cube r : Set Site)) :
    |P.sample β π s x j (fun σ => Real.log (boxMean a W σ)) -
      P.c j * ∫ σ, Real.log (boxMean a W σ) ∂(P.state β π hs x).toMeasure| ≤
      P.c j * (6 * B / b * ((isingDyadicSide r : ℝ) / isingDyadicSide a)) +
        Real.sqrt (P.c j / (s * (cube r).card)) * (|Real.log b| + |Real.log B|) := by
  let F := fun η => Real.log (boxMean a W (extendPeriod π η))
  have hL := continuous_log_boxMean a hW hb hw
  have hf : Continuous F := hL.comp (continuous_extendPeriod N π)
  have hbound (η) : |F η| ≤ |Real.log b| + |Real.log B| :=
    abs_log_le_of_mem_Icc hb (boxMean_mem_Icc a hw (extendPeriod π η))
  have hd (t) (ht : t ∈ (cube r).image π) (η) :
      |F (torusShift t η) - F η| ≤ 6 * B / b * ((isingDyadicSide r : ℝ) / isingDyadicSide a) := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    unfold F
    rw [← shift_extendPeriod]
    exact abs_log_boxMean_shift_le hr hz hb hw _
  have he := P.abs_sampling_le β π x hs hs' ((cube_nonempty r).image π) j hf hbound hd
  rw [Finset.card_image_of_injOn hπ] at he
  rw [sample, state, integral_periodLaw π _ hL]
  exact he

theorem tendsto_sample_log_boxMean_bound (j : Fin 3) (b B : ℝ) :
    Tendsto (fun n => P.c j * (6 * B / b *
      ((isingDyadicSide (innerIndex n) : ℝ) / isingDyadicSide (middle n))) +
        Real.sqrt (P.c j / (rate n * (cube (innerIndex n)).card)) *
          (|Real.log b| + |Real.log B|)) atTop (𝓝 0) := by
  have h := (tendsto_inner_div_middle.const_mul (6 * B / b)).const_mul (P.c j)
  have ht : Tendsto (fun n => P.c j / (rate n * (cube (innerIndex n)).card)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_rate_mul_inner_card
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero] using
    h.add (ht.sqrt.mul_const (|Real.log b| + |Real.log B|))

end Perturbation
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
