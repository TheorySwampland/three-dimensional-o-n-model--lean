module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Integral
import Mathlib.Analysis.Convex.Mul

/-! The weighted squared prediction bound is stable under mixtures of
the lattice signals with coefficients in the unit interval in absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Record (law mean_eq_integral integrable_continuous)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}
variable {Z : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z]
  {f : Z → Spin N → ℝ}

theorem mixture_le (hH : Continuous H) (hP : P.Valid) (hw : Weight hab H P j w)
    (ν : Measure Z) [IsProbabilityMeasure ν] (hf : Continuous (Function.uncurry f))
    {D : ℝ} (hD : ∀ z, avg H P (fun i ω σ =>
      w i ω σ * deviation hab H P j Sum.inl (f z) i ω σ ^ 2) ≤ D) :
    avg H P (fun i ω σ => w i ω σ *
      deviation hab H P j Sum.inl (fun u => ∫ z, f z u ∂ν) i ω σ ^ 2) ≤ D := by
  have := Record.law_probability hH
  let g z := deviation hab H P j Sum.inl (f z)
  have hc (z : Z) : Continuous (f z) := hf.comp (Continuous.prodMk_right z)
  have hc' (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
      Continuous (fun z => g z i ω σ) :=
    continuous_deviation hab hH P j Sum.inl hf i ω σ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hu (z : Z) (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) : |g z i ω σ| ≤ B + B := by
    have hc'' : Continuous (fun τ : Vertex T → Spin N => f z (τ (.inl i))) :=
      (hc z).comp (continuous_apply _)
    have hb (τ : Vertex T → Spin N) : |f z (τ (.inl i))| ≤ B :=
      hB (z, τ (.inl i)) (Set.mem_univ _)
    exact (abs_sub _ _).trans (add_le_add (Record.abs_look_le hab hH hc'' hb σ)
      (LayerBridge.Capacity.abs_mean_le hH hc'' hb))
  refine avg_integral_le ν hH hP
    (A := fun z i ω σ => w i ω σ * g z i ω σ ^ 2) ?_ hD
    (fun i ω σ => mul_nonneg (hw.nonneg i ω σ) (sq_nonneg _)) ?_
  · intro i ω
    have hm : Measurable (fun q : Z × (Vertex T → Spin N) => g q.1 i ω q.2) :=
      measurable_uncurry_of_continuous_of_measurable (u := fun z => g z i ω)
        (hc' i ω) fun z => (tame_deviation hab H P j hH Sum.inl (hc z) i ω).1
    refine Integrable.of_bound (((hw.measurable i ω).comp measurable_snd).mul
      (hm.pow_const 2)).aestronglyMeasurable ((B + B) ^ 2) (ae_of_all _ fun q => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (hw.nonneg _ _ _) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hw.le_one _ _ _)).trans
      (sq_le_sq.mpr ((hu q.1 i ω q.2).trans (le_abs_self _)))
  · intro i ω σ
    rw [deviation_mixture hab hH P j Sum.inl hf, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hw.nonneg _ _ _)
    exact (Even.convexOn_pow even_two).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
      (integrable_continuous (hc' i ω σ)) (integrable_continuous ((hc' i ω σ).pow 2))

theorem Input.scaled {B : ℝ} (hi : Input hab H P j B)
    (hH : Continuous H) (hP : P.Valid) (hw : Weight hab H P j w)
    {g : Spin N → ℝ} (hg : g ∈ Record.readings hab) {r : ℝ} (hr : |r| ≤ 1) :
    avg H P (fun i ω σ => w i ω σ *
      deviation hab H P j Sum.inl (fun u => r * g u) i ω σ ^ 2) ≤
      B * Real.sqrt (avg H P w) := by
  refine le_trans (avg_mono_nonneg hH hP
    (fun i ω σ => mul_nonneg (hw.nonneg i ω σ) (sq_nonneg _))
    (tame_sq_weight hw (tame_deviation hab H P j hH Sum.inl
      (Record.continuous_reading hab hg))) ?_) (hi w hw g hg)
  intro i ω σ
  apply mul_le_mul_of_nonneg_left _ (hw.nonneg _ _ _)
  simp only [deviation, prediction, Record.look_const_mul, LayerBridge.Capacity.mean_const_mul,
    ← mul_sub, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr hr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
