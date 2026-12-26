module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Mix
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Contract

/-! Convergence of the long closing transition under compact continuous tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

theorem closing_limit {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (β : ℝ) {f g : X → ℝ} {u : X → Layer N L × Layer N L}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    Tendsto (fun n : ℕ => ∫ x, f x * P N L β (n+1) (u x).1 (u x).2 * g x ∂μ)
      atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  obtain ⟨q,hq,hq',C,hC,hm⟩ := mixing N L β
  have ht : Tendsto (fun n : ℕ => q^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const C
  refine tendsto_integral_of_dominated_convergence
    (fun x => |f x| * (C+1) * |g x|) ?_ ?_ ?_ ?_
  · intro n
    exact ((hf.mul ((continuous_P N L β (n+1)).comp hu)).mul hg).aestronglyMeasurable
  · exact integrable_of_continuous μ ((hf.abs.mul continuous_const).mul hg.abs)
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (P_pos _ _ _ _)]
    have hp := (le_abs_self _).trans (hm n (u x).1 (u x).2)
    have he := mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq'.le (n := n)) hC
    rw [one_mul] at he
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hp.trans he)) (abs_nonneg _))
      (abs_nonneg _)
  · refine ae_of_all _ fun x => ?_
    have he := squeeze_zero (fun n => abs_nonneg _) (fun n => hm n (u x).1 (u x).2) ht
    have hp : Tendsto (fun n => P N L β (n+1) (u x).1 (u x).2) atTop (𝓝 1) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using he
    simpa only [mul_one] using (hp.const_mul (f x)).mul_const (g x)

theorem bridge_limit (β : ℝ) {F : (Fin (m+1) → Layer N L) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => bridge β m (n+1) F) atTop (𝓝 (path β m F)) :=
  closing_limit (Measure.pi fun _ : Fin (m+1) => law N L β) β
    (u := fun s => (s (Fin.last m),s 0)) hF (continuous_density N L β m)
    ((continuous_apply (Fin.last m)).prodMk (continuous_apply 0))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
