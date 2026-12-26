module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Observable

/-! Integrability for the individual terms in the external-data estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both)

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {C D l r : ℝ} {A F : (V → ℝ) → ℝ}

theorem continuous_integrable (a b c d : Fin N) (hc : Continuous F) :
    Integrable (fun η => F (total a b c d η)) (prior V N) :=
  (hc.comp (continuous_total a b c d)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem weighted_ae (ha : Distinct a b c d) (u v : E → V) (J s : E → ℝ)
    (hm : ∀ y, Box y → mass y (plus u v J s y) * A y = F y) :
    (fun η => Real.exp (exterior a b c d u v J η) * F (total a b c d η)) =ᵐ[prior V N]
      (fun η => weight a b c d u v J s η * A (total a b c d η)) := by
  filter_upwards [ae_box (V := V) ha] with η hη
  rw [weight, mul_assoc, hm _ hη]

theorem integrable_avg (ha : Distinct a b c d) (u v : E → V) (J s : E → ℝ)
    (hm : ∀ y, Box y → mass y (plus u v J s y) * A y = F y)
    (hi : Integrable (fun η => F (total a b c d η)) (prior V N)) :
    Integrable (fun η => weight a b c d u v J s η * A (total a b c d η)) (prior V N) :=
  (compact_mul (continuous_exterior a b c d u v J).rexp hi).congr (weighted_ae ha u v J s hm)

theorem integrable_radius (i : V) {f : ℝ → ℝ} (hc : Continuous F)
    (hi : Integrable (fun x => f (both a b c d x)) (sphereLaw N)) :
    Integrable (fun η => f (total a b c d η i) * F (total a b c d η)) (prior V N) := by
  have hj := (measurePreserving_eval (fun _ : V => sphereLaw N) i).integrable_comp_of_integrable hi
  exact (compact_mul (hc.comp (continuous_total a b c d)) hj).congr (.of_forall fun _ => mul_comm _ _)

theorem integrable_high (hY : Radius (sphereLaw N) (both a b c d) N.val C)
    (hl : 1 ≤ l) (hl' : l < 2) (r : ℝ) :
    Integrable (fun x => high l r (both a b c d x)) (sphereLaw N) := by
  have hm := hY.cont.measurable
  have ha : Measurable fun x => high l r (both a b c d x) :=
    Measurable.ite (measurableSet_le measurable_const hm) (hm.pow_const _) measurable_const
  refine (hY.inverse (zero_le_one.trans hl) hl').1.mono' ha.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (high_nonneg _ _ (hY.mem x).1)]
  unfold high
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (hY.mem x).1 _

variable [DecidableEq V] (ha : Distinct a b c d) (h : Network u v J D) (s : E → ℝ)

include h in
theorem integrable_belowMass (hY : Radius (sphereLaw N) (both a b c d) N.val C)
    (i : V) (hr : 0 < r) :
    Integrable (fun η => belowMass u v J s (total a b c d η) i r) (prior V N) := by
  have hm := (continuous_apply i).comp (continuous_total (V := V) a b c d)
  have hs := (continuous_integrable a b c d (continuous_mass u v J s)).indicator
    (measurableSet_lt hm.measurable (measurable_const (a := r)))
  exact hs.add (integrable_radius i (continuous_visitMass h s i) (hY.inverse_low hr).1)

include ha h

theorem integrable_shift (i : V) : Integrable
    (fun η => weight a b c d u v J s η * shift u v J s (total a b c d η) i) (prior V N) :=
  integrable_avg ha u v J s (F := fun y => y i * imbalance u v J s y i)
    (fun _ hy => mass_shift u v h.strength s hy i)
    (continuous_integrable _ _ _ _ ((continuous_apply i).mul (continuous_imbalance u v J s i)))

theorem integrable_tail (i : V) (K : ℝ) : Integrable
    (fun η => weight a b c d u v J s η * tailAvg u v J s (total a b c d η) i K) (prior V N) :=
  integrable_avg ha u v J s (F := fun y => tailMass u v J s y i K)
    (fun _ hy => mass_tail h s hy i K) (continuous_integrable _ _ _ _ (continuous_tailMass h s i K))

theorem integrable_above (hY : Radius (sphereLaw N) (both a b c d) N.val C)
    (i : V) (hl : 1 ≤ l) (hl' : l < 2) (r : ℝ) : Integrable
    (fun η => weight a b c d u v J s η * above u v J s (total a b c d η) i l r) (prior V N) :=
  integrable_avg ha u v J s (F := fun y => high l r (y i) * imbalance u v J s y i)
    (fun _ hy => mass_above h s hy i l r)
    (integrable_radius i (continuous_imbalance u v J s i) (integrable_high hY hl hl' r))

theorem integrable_below (hY : Radius (sphereLaw N) (both a b c d) N.val C)
    (i : V) (hr : 0 < r) : Integrable
    (fun η => weight a b c d u v J s η * below u v J s (total a b c d η) i r) (prior V N) :=
  integrable_avg ha u v J s (F := fun y => belowMass u v J s y i r)
    (fun _ hy => mass_below h s hy i r) (integrable_belowMass h s hY i hr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
