module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Dominated

/-!
# The gradient of an angle against a lattice limit

The integral of the current against the gradient of an angle, constant
near the spectators, is the sum of their variations at the angle.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Lattice.Contact (gradient bondMean bondMean_tendsto)
open Lattice.Bound (IsLimit tendsto_cell)
open Metric Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {a : ℕ → Spacing} {H : Mixed} {n : ℕ} {y : Config 2 n} {ξ : RealTest}

theorem reading_measurable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (ξ : RealTest) (l : Fin n → Label)
    (q : Fin n → Site) :
    Measurable fun p : Point 2 => reading ν z b ξ l q (Collision.cell b p) :=
  (measurable_of_countable (reading ν z b ξ l q)).comp (Collision.measurable_cell b)

theorem limit_ward (hν : IsFreeBoundaryState betaChi ν) (hH : IsLimit ν z a H)
    (ha : Vanishing a) (l : Fin n → Label) (hy : Function.Injective y)
    (hξ : HasCompactSupport ⇑ξ) (hc : ∀ k, ∃ c : ℝ, ∀ᶠ p in 𝓝 (y k), ξ p = c) :
    ∫ p, ∑ i, gradient ξ i p * H (n + 1) (headed i l) (Fin.cons p y) =
      ∑ k, ξ (y k) * H n (varied l k) y := by
  obtain ⟨c, ε, hε, hl⟩ := exists_locked hc
  have hv (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, (a j).val < δ :=
    (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha).eventually (gt_mem_nhds hδ)
  let q (j : ℕ) : Fin n → Site := Collision.cell (a j) ∘ y
  have hq : Tendsto (fun j => position (a j) ∘ q j) atTop (𝓝 y) :=
    tendsto_cell ha tendsto_const_nhds
  have hr : Tendsto (fun j => ∑ k, ξ (position (a j) (q j k)) *
      latticeCorrelation ν (observable z) (a j) (varied l k) (q j)) atTop
      (𝓝 (∑ k, ξ (y k) * H n (varied l k) y)) :=
    tendsto_finsetSum _ fun k _ => ((ξ.continuous.tendsto (y k)).comp
      (tendsto_pi_nhds.mp hq k)).mul (hH.tendsto (varied l k) hy hq)
  choose R D hD hd using fun i => hl.dominated hε hξ hH ha l hy i
  have hi : Tendsto (fun j => ∫ p, reading ν z (a j) ξ l (q j) (Collision.cell (a j) p)) atTop
      (𝓝 (∫ p, ∑ i, gradient ξ i p * H (n + 1) (headed i l) (Fin.cons p y))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => ∑ i, (closedBall (0 : Point 2) (R i)).indicator (fun _ => D i) p)
      (.of_forall fun j => (reading_measurable ν z (a j) ξ l (q j)).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [eventually_all.mpr hd] with j hj
      refine .of_forall fun p => ?_
      rw [Real.norm_eq_abs, reading]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hj i p)
    · exact integrable_finsetSum _ fun i _ => (integrable_indicator_iff
        isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · filter_upwards [(finite_range y).countable.ae_notMem volume] with p hp
      have hinj := cons_injective hy fun k hk => hp ⟨k, hk.symm⟩
      refine tendsto_finsetSum _ fun i _ => (bondMean_tendsto ha i (gradient ξ i) p).mul ?_
      have hx := tendsto_cell ha (tendsto_const_nhds (x := (Fin.cons p y : Config 2 (n + 1))))
      simp only [cell_cons] at hx
      exact hH.tendsto (headed i l) hinj hx
  refine tendsto_nhds_unique hi (hr.congr' ?_)
  filter_upwards [hv (ε / 4) (by positivity)] with j hj
  exact (cell_ward hν hξ fun k => hl.flat hξ (by linarith) k (l k)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
