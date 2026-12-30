module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Estimate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An exhaustion of the two-point integration domain by pairs
of points where the annular window has already reached one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def missing (n : ℝ) := {z : Point 2 | window n z ≠ 1}

def missedPair (n : ℝ) := {a : Point 2 × Point 2 | a.1 ∈ missing n ∨ a.2 ∈ missing n}

theorem measurable_missing (n : ℝ) : MeasurableSet (missing n) :=
  (measurableSet_eq_fun (window_smooth n).continuous.measurable measurable_const).compl

theorem measurable_pair (n : ℝ) : MeasurableSet (missedPair n) :=
  (measurable_fst (measurable_missing n)).union (measurable_snd (measurable_missing n))

theorem indicator_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {E : ℝ → Set X} (hm : ∀ n, MeasurableSet (E n))
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n) :
    Tendsto (fun n => ∫ x, (E n).indicator f x ∂μ) atTop (𝓝 0) := by
  have hz : (∫ _ : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun n => (hf.indicator (hm n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hf.norm ?_
  · by_cases hx : x ∈ E n
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · filter_upwards [he] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    exact (Set.indicator_of_notMem hn f).symm

theorem missing_limit {f : Point 2 → ℝ} (hf : Integrable f area) :
    Tendsto (fun n => ∫ z, (missing n).indicator f z ∂area) atTop (𝓝 0) := by
  refine indicator_limit hf measurable_missing ?_
  filter_upwards [area.ae_ne 0] with z hz
  filter_upwards [window_eventually hz] with n hn
  exact fun h => h hn

theorem pair_limit {f : Point 2 × Point 2 → ℝ} (hf : Integrable f (area.prod area)) :
    Tendsto (fun n => ∫ z, ∫ q, (missedPair n).indicator f (z, q) ∂area ∂area)
      atTop (𝓝 0) := by
  have he : ∀ᵐ a ∂area.prod area, ∀ᶠ n in atTop, a ∉ missedPair n := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (area.ae_ne 0),
      Measure.quasiMeasurePreserving_snd.ae (area.ae_ne 0)] with a ha hb
    filter_upwards [window_eventually ha, window_eventually hb] with n hn hm
    exact fun h => h.elim (fun h' => h' hn) (fun h' => h' hm)
  exact (indicator_limit hf measurable_pair he).congr
    (fun n => integral_prod _ (hf.indicator (measurable_pair n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
