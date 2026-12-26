module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Finite

/-! Absolute integrability and angular expansion of the mean at any measure supported on the bounded records. -/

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

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ) {s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem integrable_coeff (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p k : Bool) (i : Side E) :
    Integrable (fun x => coeff G t s p k x i) ν := by
  obtain ⟨M,hM⟩ := uniform_coeff G t hs K
  have h := (measurable_pi_apply i).comp (measurable_coeff G t hs p k)
  refine Integrable.of_bound h.aestronglyMeasurable M ?_
  filter_upwards [hq,hT] with x hq' hT'
  rw [Real.norm_eq_abs]
  exact hM x hq' hT' p k i

theorem integrable_term (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p k : Bool) (i : Side E) :
    Integrable (fun x => coeff G t s p k x i * Word.observe G s (word G p k i) x) ν :=
  (integrable_coeff G t hs hq hT p k i).mul_bdd (c := 1)
    (Word.measurable_observe G s _).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Word.observe_le G s _ x)

theorem integrable_rate (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => rate G t s x i) ν := by
  simp_rw [rate_eq]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun k _ =>
    integrable_term G t hs hq hT p k i

theorem integral_sum (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    (∫ x, ∑ i, rate G t s x i ∂ν) =
      ∑ p, ∑ k, ∫ x, ∑ i, weight G t s p k (View.record G s x) i *
        Word.observe G s (word G p k i) x ∂ν := by
  have he (x : Snapshot N V E) : (∑ i, rate G t s x i) =
      ∑ p, ∑ k, ∑ i, coeff G t s p k x i * Word.observe G s (word G p k i) x := by
    simp only [rate_eq]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hi p k := integrable_finsetSum univ fun i _ => integrable_term G t hs hq hT p k i
  simp_rw [he,weight_record]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun k _ => hi p k]
  exact sum_congr rfl fun p _ => integral_finsetSum _ fun k _ => hi p k

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
