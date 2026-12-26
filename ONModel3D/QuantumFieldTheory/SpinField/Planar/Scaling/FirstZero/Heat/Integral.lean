module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Sampling.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Integrate along the given sequence of spacings. Every sampled
kernel is measurable almost everywhere because the diagonal is null.
The common envelope also controls distinct points in a single cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : State} {z : UnitFn} {a : ℕ → Spacing} {K : Shape}

theorem Sampled.aestronglyMeasurable (hk : Sampled ν z a K) :
    AEStronglyMeasurable (Function.uncurry K) volume :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (measurable_grid ν z (a j)).aestronglyMeasurable)
    (ae_ne.mono fun u hu => hk u.1 u.2 hu)

theorem integrate {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {K : Shape}
    (h : Regular ν z Δ) (hS : IsRawField S) (hv : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ)
    (hk : Sampled ν z a K) : Represents μ K := by
  intro f g
  let F (u : Point 2 × Point 2) := K u.1 u.2 * f u.1 * g u.2
  let G (j : ℕ) (u : Point 2 × Point 2) :=
    grid ν z (a j) u.1 u.2 * f (rounded (a j) u.1) * g (rounded (a j) u.2)
  have ha := Ratio.tendsto_atBot_of_vanishing hv
  have hs : ∀ᶠ j : ℕ in atTop, (a j).val ≤ 1 := hv.eventually_le_const zero_lt_one
  obtain ⟨C,_,hc⟩ := h.dominated (p := 2) (by linarith only [h.upper])
  let B (u : Point 2 × Point 2) :=
    C * ((1 + ‖u.1-u.2‖ ^ (-(2:ℝ))) * gridBound f u.1 * gridBound g u.2)
  have hi : Integrable B :=
    (integrable_envelope (p := 2) (by norm_num) (by norm_num) f g).const_mul C
  have hb : ∀ᶠ j in atTop, ∀ u : Point 2 × Point 2, u.1 ≠ u.2 → ‖G j u‖ ≤ B u := by
    filter_upwards [ha.eventually hc,hs] with j hj hj' u hu
    have hd := hj _ _ hu
    have hf := rounded_le f hj' u.1
    have hg := rounded_le g hj' u.2
    simp only [G,B,Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul (mul_le_mul hd hf (abs_nonneg _) ((abs_nonneg _).trans hd)) hg
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hf))
  have ht (u : Point 2 × Point 2) (hu : u.1 ≠ u.2) :
      Tendsto (fun j => G j u) atTop (𝓝 (F u)) :=
    ((hk _ _ hu).mul (f.continuous.continuousAt.tendsto.comp
      ((tendsto_rounded u.1).comp ha))).mul
        (g.continuous.continuousAt.tendsto.comp ((tendsto_rounded u.2).comp ha))
  constructor
  · refine hi.mono' ((hk.aestronglyMeasurable.mul
      (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
        (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [ae_ne] with u hu
    exact le_of_tendsto (ht u hu).norm (hb.mono fun _ hj => hj u hu)
  · refine tendsto_nhds_unique_of_eventuallyEq (tendsto_pair hl f g)
      (tendsto_integral_filter_of_dominated_convergence (F := G) (f := F) B
        (hs.mono fun j hj => (integrable_pair_grid ν z f g (a j) hj).aestronglyMeasurable)
        (hb.mono fun _ hj => ae_ne.mono hj) hi (ae_ne.mono ht)) ?_
    exact hs.mono fun j hj => pair_grid h.free hS z f g (a j) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
