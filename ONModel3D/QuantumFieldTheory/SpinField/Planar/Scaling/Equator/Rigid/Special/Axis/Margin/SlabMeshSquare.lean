module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence in measure with convergence of second moments gives mean-square convergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory
open scoped Topology

theorem integral_sq_sub_tendsto {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {u : ℕ → Ξ → ℝ} {v : Ξ → ℝ} (hu : ∀ n, MemLp (u n) 2 ρ) (hv : MemLp v 2 ρ)
    (h : TendstoInMeasure ρ u atTop v)
    (h₂ : Tendsto (fun n => ∫ ξ, u n ξ ^ 2 ∂ρ) atTop (𝓝 (∫ ξ, v ξ ^ 2 ∂ρ))) :
    Tendsto (fun n => ∫ ξ, (u n ξ - v ξ) ^ 2 ∂ρ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun i hi => ?_
  obtain ⟨j,hj,hjv⟩ := (h.comp hi).exists_seq_tendsto_ae
  let a (n : ℕ) := u (i (j n))
  let B (ξ : Ξ) := 4 * v ξ ^ 2
  let m (n : ℕ) (ξ : Ξ) := min ((a n ξ + v ξ) ^ 2) (B ξ)
  have ha (n : ℕ) : MemLp (a n) 2 ρ := hu _
  have hv₂ := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hB : Integrable B ρ := hv₂.const_mul 4
  have hm (n : ℕ) : AEStronglyMeasurable (m n) ρ :=
    ((((ha n).aestronglyMeasurable.add hv.aestronglyMeasurable).aemeasurable.pow_const 2).min
      hB.aemeasurable).aestronglyMeasurable
  have hb (n : ℕ) (ξ : Ξ) : ‖m n ξ‖ ≤ B ξ := by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))]
    exact min_le_right _ _
  have hlim : ∀ᵐ ξ ∂ρ, Tendsto (fun n => m n ξ) atTop (𝓝 (B ξ)) := by
    filter_upwards [hjv] with ξ hξ
    have he : (v ξ + v ξ) ^ 2 = B ξ := by dsimp only [B]; ring
    simpa only [m, he, min_self, a, Function.comp_apply] using
      ((hξ.add (tendsto_const_nhds (x := v ξ))).pow 2).min
        (tendsto_const_nhds (x := B ξ))
  have hd := tendsto_integral_of_dominated_convergence B hm hB
    (fun n => .of_forall (hb n)) hlim
  have hbound (n : ℕ) :
      (∫ ξ, (a n ξ - v ξ) ^ 2 ∂ρ) ≤
        2 * (∫ ξ, a n ξ ^ 2 ∂ρ) + 2 * (∫ ξ, v ξ ^ 2 ∂ρ) - ∫ ξ, m n ξ ∂ρ := by
    have ha₂ := (memLp_two_iff_integrable_sq (ha n).aestronglyMeasurable).mp (ha n)
    have hz := (ha n).sub hv
    have hzi := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz
    have H := (ha₂.const_mul 2).add (hv₂.const_mul 2)
    have hmi := hB.mono' (hm n) (.of_forall (hb n))
    calc
      _ ≤ ∫ ξ, (2 * a n ξ ^ 2 + 2 * v ξ ^ 2) - m n ξ ∂ρ :=
        integral_mono_ae hzi (H.sub hmi) (.of_forall fun ξ => by
          change (a n ξ - v ξ) ^ 2 ≤ 2 * a n ξ ^ 2 + 2 * v ξ ^ 2 - m n ξ
          calc
            _ = 2 * a n ξ ^ 2 + 2 * v ξ ^ 2 - (a n ξ + v ξ) ^ 2 := by ring
            _ ≤ _ := sub_le_sub_left (min_le_left _ _) _)
      _ = _ := by
        have he := integral_sub H hmi
        simp only [Pi.add_apply] at he
        rw [he, integral_add (ha₂.const_mul 2) (hv₂.const_mul 2)]
        simp only [integral_const_mul]
  refine ⟨j, tendsto_const_nhds.squeeze ?_ (fun n => integral_nonneg fun _ => sq_nonneg _)
    hbound⟩
  have hlim₂ := (h₂.comp (hi.comp hj.tendsto_atTop)).const_mul 2
  have hh := (hlim₂.add (tendsto_const_nhds (x := 2 * ∫ ξ, v ξ ^ 2 ∂ρ))).sub hd
  have he : 2 * (∫ ξ, v ξ ^ 2 ∂ρ) + 2 * (∫ ξ, v ξ ^ 2 ∂ρ) - (∫ ξ, B ξ ∂ρ) = 0 := by
    rw [show (∫ ξ, B ξ ∂ρ) = 4 * ∫ ξ, v ξ ^ 2 ∂ρ from integral_const_mul ..]
    ring
  simpa only [he, Function.comp_def, a] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
