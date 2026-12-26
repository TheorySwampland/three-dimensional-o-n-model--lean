module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Integral

/-! After rotation the four record coefficients are absolutely integrable, both at each fixed angle and on the joint angle and sample space. This gives the four signed phase averages of the transport derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] {s K θ : ℝ} {ν : Measure (Snapshot N V E)}

theorem measurable_snapshot (θ : ℝ) : Measurable (snapshot G θ) := by
  simpa only [Function.comp_def, Function.uncurry] using
    (Rotation.continuous_snapshot G).measurable.comp (measurable_prodMk_left (x := θ))

theorem bounded_map (hg : ∀ᵐ x ∂ν, Swing.Good G s K x) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    ∀ᵐ x ∂ν.map (snapshot G θ), Flow.Bounded K x.1 := by
  refine (ae_map_iff (measurable_snapshot G θ).aemeasurable ?_).mpr
    (hg.mono fun _ hx => (hx θ hθ).1)
  simp only [Flow.Bounded, Set.ofPred_forall]
  exact MeasurableSet.iInter fun l =>
    measurableSet_le (((measurable_pi_apply l).comp measurable_fst.snd).norm) measurable_const

theorem radius_map (hg : ∀ᵐ x ∂ν, Swing.Good G s K x) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    ∀ᵐ x ∂ν.map (snapshot G θ), ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2 := by
  refine (ae_map_iff (measurable_snapshot G θ).aemeasurable ?_).mpr
    (hg.mono fun _ hx => (hx θ hθ).2)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage
    ((measurable_pi_apply i).comp (Swing.continuous_T G s).measurable)

variable [DecidableEq V] [DecidableEq E] [IsFiniteMeasure ν] (t : E → ℝ)

theorem integrable_map (hs : 0 < s) (hg : ∀ᵐ x ∂ν, Swing.Good G s K x)
    (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) (p k : Bool) (i : Side E) :
    Integrable (fun x => coeff G t s p k x i) (ν.map (snapshot G θ)) :=
  integrable_coeff G t hs (bounded_map G hg hθ) (radius_map G hg hθ) p k i

theorem integrable_snapshot (hs : 0 < s) (hg : ∀ᵐ x ∂ν, Swing.Good G s K x)
    (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) (p k : Bool) (i : Side E) :
    Integrable (fun x => coeff G t s p k (snapshot G θ x) i) ν :=
  (integrable_map G t hs hg hθ p k i).comp_measurable (measurable_snapshot G θ)

theorem integrable_joint (hs : 0 < s) (hg : ∀ᵐ x ∂ν, Swing.Good G s K x)
    (p k : Bool) (i : Side E) :
    Integrable (fun y => coeff G t s p k (snapshot G y.1 y.2) i) (Swing.quarter.prod ν) := by
  obtain ⟨M,hM⟩ := uniform_coeff G t hs K
  have hm := ((measurable_pi_apply i).comp (measurable_coeff G t hs p k)).comp
    (Rotation.continuous_snapshot G).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable M ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae Swing.ae_angle,
    Measure.quasiMeasurePreserving_snd.ae hg] with y hθ hx
  rw [Real.norm_eq_abs]
  exact hM (snapshot G y.1 y.2) (hx y.1 hθ).1 (hx y.1 hθ).2 p k i

omit [IsFiniteMeasure ν] in
theorem integral_map_eq (hs : 0 < s) (θ : ℝ) :
    (∫ x, Swing.total G t s θ x ∂ν) = ∫ y, ∑ i, rate G t s y i ∂ν.map (snapshot G θ) := by
  have hm : Measurable (fun y => ∑ i, rate G t s y i) :=
    Finset.measurable_sum _ fun i _ => Swing.measurable_rate G t hs i
  rw [integral_map (measurable_snapshot G θ).aemeasurable hm.aestronglyMeasurable]
  rfl

theorem integral_snapshot (hs : 0 < s) (hg : ∀ᵐ x ∂ν, Swing.Good G s K x)
    (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    (∫ x, Swing.total G t s θ x ∂ν) =
      ∑ p, ∑ k, ∫ y, ∑ i, weight G t s p k (View.record G s y) i *
        Word.observe G s (word G p k i) y ∂ν.map (snapshot G θ) := by
  rw [integral_map_eq G t hs]
  exact integral_sum G t hs (bounded_map G hg hθ) (radius_map G hg hθ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
