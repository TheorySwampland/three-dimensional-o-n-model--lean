module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.TwoScale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxSampling
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SampleCompare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Projection

/-! Removing the sampling bias for a fixed box before sending its size
to infinity, continuity/quenched.md, lines 80–88. The two passages to the
intermediate box use the same absolute two-scale estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA
open Periodic (cube)
open scoped Topology

variable {N : ℕ+} {W : Spin N → ℝ} {b B : ℝ}

theorem abs_integral_log_boxMean_sub_le (ν : ProbabilityMeasure (SpinConfiguration N))
    (a r : ℕ) (hW : Continuous W) (hb : 0 < b) (hw : ∀ v, W v ∈ Set.Icc b B) :
    |(∫ σ, Real.log (boxMean a W σ) ∂ν.toMeasure) -
      ∫ σ, Real.log (boxMean r W σ) ∂ν.toMeasure| ≤
      (∫ σ, |boxMean a W σ - boxMean r W σ| ∂ν.toMeasure) / b := by
  have hi (m : ℕ) := (continuous_log_boxMean m hW hb hw).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  rw [← integral_sub (hi a) (hi r), ← integral_div]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ?_ ?_)
  · exact (((continuous_boxMean a hW).sub (continuous_boxMean r hW)).abs.div_const b)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ae_of_all _ fun σ => abs_log_sub_log_le hb (boxMean_mem_Icc a hw σ).1
      (boxMean_mem_Icc r hw σ).1

namespace Perturbation

private theorem sample_triangle {A D X Y R S Z c : ℝ} (hc : 0 ≤ c)
    (ha : |A - D| ≤ R) (hd : |D - c * Y| ≤ S) (hxy : |X - Y| ≤ Z / b) :
    |A - c * X| ≤ R + (S + c / b * Z) := by
  refine (abs_sub_le _ D _).trans (add_le_add ha ?_)
  refine (abs_sub_le _ (c * Y) _).trans (add_le_add hd ?_)
  rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg hc, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hxy hc

variable (P : Perturbation N) {β K : ℝ} {ι : Type*} {l : Filter ι} {n : ι → ℕ}

private theorem abs_sample_box_le {T : Type} [AddCommGroup T] [Fintype T] (π : Site →+ T)
    {s : ℝ} (hs : Valid s P.c) (hs' : 0 < s) (β x : ℝ) (j : Fin 3)
    (hW : Continuous W) (hb : 0 < b) (hw : ∀ v, W v ∈ Set.Icc b B)
    (hmark : ∀ j v, |P.mark j v| ≤ K) (a : ℕ) {r m : ℕ} (hr : r ≤ m)
    (hp : Set.InjOn π (cube r : Set Site)) :
    let ν := P.state β π hs x
    let L := ∫ σ, |boxMean a W σ - boxMean m W σ| ∂ν.toMeasure
    |P.sample β π s x j (fun σ => Real.log (boxMean a W σ)) -
      P.c j * ∫ σ, Real.log (boxMean a W σ) ∂ν.toMeasure| ≤
      Real.exp (4 * K) * P.c j / b * L +
        (P.c j * (6 * B / b * ((isingDyadicSide r : ℝ) / isingDyadicSide m)) +
          Real.sqrt (P.c j / (s * (cube r).card)) * (|Real.log b| + |Real.log B|) +
          P.c j / b * L) := by
  intro ν L
  have hpos (k : ℕ) (σ : SpinConfiguration N) := (boxMean_mem_Icc k hw σ).1
  have h₁ := P.abs_sample_log_sub_le β π x hs hs' hmark j (continuous_boxMean a hW)
    (continuous_boxMean m hW) hb (hpos a) (hpos m)
  have h₂ := P.abs_sample_log_boxMean_le β π x hs hs' j hW hb hw hr hp
  exact sample_triangle (P.coeff j) h₁ h₂ (abs_integral_log_boxMean_sub_le ν a m hW hb hw)

theorem tendsto_sample_sub_box (hn : Tendsto n l atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hβ : 0 < β) (x : ℝ) (j : Fin 3) (hW : Continuous W) (hb : 0 < b)
    (hw : ∀ v, W v ∈ Set.Icc b B) (hmark : ∀ j v, |P.mark j v| ≤ K) :
    Tendsto (fun p : ℕ × ι =>
      P.sample β (dyadicProjection (outer (n p.2))) (rate (n p.2)) x j
        (fun σ => Real.log (boxMean p.1 W σ)) -
      P.c j * ∫ σ, Real.log (boxMean p.1 W σ)
        ∂(P.state β (dyadicProjection (outer (n p.2))) (hs p.2) x).toMeasure)
      (Filter.curry atTop l) (𝓝 0) := by
  have hproj : Tendsto (Prod.snd : ℕ × ι → ι) (Filter.curry atTop l) l :=
    tendsto_snd.mono_left curry_le_prod
  have hu := P.tendsto_abs_two_scale hn hs hβ x hW
  have ha := hu.const_mul (Real.exp (4 * K) * P.c j / b)
  have hm := (P.tendsto_sample_log_boxMean_bound j b B).comp (hn.comp hproj)
  have ht := ha.add (hm.add (hu.const_mul (P.c j / b)))
  rw [mul_zero, mul_zero, add_zero, add_zero] at ht
  refine squeeze_zero_norm (fun p => ?_) ht
  rw [Real.norm_eq_abs]
  exact P.abs_sample_box_le (dyadicProjection (outer (n p.2))) (hs p.2) (rate_pos _)
    β x j hW hb hw hmark p.1 (innerIndex_le_middle _) (injOn_cube (innerIndex_le_outer _))

end Perturbation
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
