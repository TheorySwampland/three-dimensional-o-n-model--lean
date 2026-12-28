module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Energy

/-! Transport of a normalized Gibbs density under a one-site angle shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)

abbrev State := ProbabilityMeasure (SpinConfiguration 2)

def move (x : Site) (t : ℝ) (σ : SpinConfiguration 2) :=
  Function.update σ x (turn t (σ x))

def Comparison (ν : State) (x : Site) (β : ℝ) : Prop :=
  ∀ (t : ℝ) (A B : Set (SpinConfiguration 2)), MeasurableSet A → MeasurableSet B →
    MapsTo (move x t) A B → ν.toMeasure.real A ≤ exp (factor β * |t|) * ν.toMeasure.real B

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : State} {x : Site} {β : ℝ} {f : Ω → SpinConfiguration 2} {w : Ω → ℝ}

theorem comparison (hw : Integrable w μ) (hn : ∀ z, 0 ≤ w z) (hf : Measurable f)
    (hg : ∀ A, MeasurableSet A → ν.toMeasure.real A = ∫ z in f ⁻¹' A, w z ∂μ)
    (h : ∀ t, ∃ g : Ω → Ω, MeasurePreserving g μ μ ∧ MeasurableEmbedding g ∧
      (∀ z, f (g z) = move x t (f z)) ∧ (∀ z, w z ≤ exp (factor β * |t|) * w (g z))) :
    Comparison ν x β := by
  intro t A B ha hb hm
  obtain ⟨g,hg',he,hm',hle⟩ := h t
  rw [hg A ha,hg B hb,← integral_indicator (hf ha),← integral_indicator (hf hb),
    ← hg'.integral_comp he ((f ⁻¹' B).indicator w),← integral_const_mul]
  refine integral_mono (hw.indicator (hf ha))
    ((hg'.integrable_comp_of_integrable (hw.indicator (hf hb))).const_mul _) ?_
  intro z
  change (f ⁻¹' A).indicator w z ≤ _ * (f ⁻¹' B).indicator w (g z)
  by_cases hz : z ∈ f ⁻¹' A
  · have hz' : g z ∈ f ⁻¹' B := by
      change f (g z) ∈ B
      rw [hm']
      exact hm hz
    rw [indicator_of_mem hz,indicator_of_mem hz']
    exact hle z
  rw [indicator_of_notMem hz]
  exact mul_nonneg (exp_pos _).le (indicator_nonneg (fun i _ => hn i) _)

theorem event (hw : Integrable w μ) (hn : ∀ z, 0 ≤ w z) (hf : Measurable f)
    (h : ν.toMeasure = (μ.withDensity (fun z => ENNReal.ofReal (w z))).map f)
    (A : Set (SpinConfiguration 2)) (ha : MeasurableSet A) :
    ν.toMeasure.real A = ∫ z in f ⁻¹' A, w z ∂μ := by
  rw [measureReal_def,h,Measure.map_apply hf ha,withDensity_apply _ (hf ha),
    ← ofReal_integral_eq_lintegral_ofReal hw.integrableOn (.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end
