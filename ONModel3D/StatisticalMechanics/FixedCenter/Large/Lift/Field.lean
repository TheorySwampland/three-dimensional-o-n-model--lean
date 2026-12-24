module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Radius

/-! Bounds for positive fields extend to nonnegative fields by continuity on
a finite graph, uniform-phase-diagram/arm/lift.md, lines 30–33. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open Filter MeasureTheory LeeYang PhaseDiagram
open scoped Topology

variable {I E : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

theorem mean_sub {W F G : (I → Spin N) → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hG : Continuous G) : mean W (fun σ => F σ - G σ) = mean W F - mean W G := by
  have hi (H : (I → Spin N) → ℝ) (hH : Continuous H) :
      Integrable (fun σ => H σ * Real.exp (W σ)) (prior I N) :=
    (hH.mul hW.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mean, mean, mean, ← sub_div, ← integral_sub (hi F hF) (hi G hG)]
  exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => sub_mul _ _ _))

/-- The full form is the transverse two-point function minus the covariance of
the coordinate along the field. -/
theorem full_eq {W : (I → Spin N) → ℝ} (hW : Continuous W) (x : I → ℝ) :
    full a b W x = ∑ i, ∑ j, x i * x j *
      (mean W (fun σ => (σ i).val b * (σ j).val b) -
        (mean W (fun σ => (σ i).val a * (σ j).val a) -
          mean W (fun σ => (σ i).val a) * mean W fun σ => (σ j).val a)) := by
  have hc (i : I) (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))
  rw [full, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mean_sub hW (F := fun σ => (σ i).val a * (σ j).val a)
    (G := fun σ => (σ i).val b * (σ j).val b) ((hc i a).mul (hc j a)) ((hc i b).mul (hc j b))]
  ring

variable [Fintype E] {u v : E → I} {J : E → ℝ} {h : I → ℝ}

/-- Means depend continuously on a constant added to the field. -/
theorem continuous_mean {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Continuous fun δ : ℝ => mean (Plane.energy a u v J (fun i => h i + δ) 0) F := by
  have hp : Continuous fun q : ℝ × (I → Spin N) =>
      Plane.energy a u v J (fun i => h i + q.1) 0 q.2 := by
    refine (((Plane.continuous_exchange u v J).comp continuous_snd).add ?_).add continuous_const
    refine continuous_finsetSum _ fun i _ => (continuous_const.add continuous_fst).mul ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  have hi {G : ℝ × (I → Spin N) → ℝ} (hG : Continuous G) :
      Continuous fun δ : ℝ => ∫ σ, G (δ, σ) ∂prior I N := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := prior I N)
        (f := fun δ σ => G (δ, σ)) hG isCompact_univ
  refine (hi ((hF.comp continuous_snd).mul hp.rexp)).div (hi hp.rexp) fun δ => ?_
  exact (LeeYang.partition_pos (hp.comp (Continuous.prodMk_right δ))).ne'

theorem continuous_full (x : I → ℝ) :
    Continuous fun δ : ℝ => full a b (Plane.energy a u v J (fun i => h i + δ) 0) x := by
  have hc (i : I) (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))
  exact ((continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_mean (hc i a))).pow 2).sub (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_mean
        (((hc i a).mul (hc j a)).sub ((hc i b).mul (hc j b)))))

/-- Pass a lower bound to the limit of a vanishing added field. -/
theorem le_of_field {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ δ, 0 < δ → δ ≤ 1 → f δ ≤ g δ) : f 0 ≤ g 0 := by
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact h δ hδ.1 hδ.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
