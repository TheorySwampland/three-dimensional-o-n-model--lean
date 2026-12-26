module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Measurable

/-! Absolute integrability of the exceptional cost and the retained angular tests. The singular factors are always integrated together with the terminal response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (rate U W)
open Velocity (radius)
open Word (floorSize)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (u : E → ℝ) {t b s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem integrable_U (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => U G u s x i) ν := by
  obtain ⟨L,hL,h⟩ := Velocity.response_bound G u hs K
  refine Integrable.of_bound (Swing.continuous_U G u hs i).aestronglyMeasurable
    (L * (|K| * 2)) ?_
  filter_upwards [hq,hT] with x hq' hT'
  rw [Real.norm_of_nonneg (Velocity.U_nonneg G u hs x i)]
  exact (h x hq' hT' i).1.trans <| mul_le_mul_of_nonneg_left
    (mul_le_mul ((hq'.amp G true i).trans (le_abs_self _))
      (hT' i).2 (norm_nonneg _) (abs_nonneg _)) hL

theorem integrable_cost (hb : 0 < b) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => Difference.cost G u b s x i) ν := by
  have he : Continuous (fun x => Difference.cost G u b s x i) :=
    (Swing.continuous_U G u hs i).mul
      ((Swing.continuous_U G u hs i).min (continuous_const (y := b⁻¹)))
  refine ((integrable_U G u hs hq hT i).mul_const b⁻¹).mono' he.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (cost_nonneg G u hb hs x i)]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Velocity.U_nonneg G u hs x i)

theorem integrable_factor_mul (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => factor G x i * U G u s x i) ν := by
  simp_rw [factor_mul]
  exact ((integrable_U G u hs hq hT i).fun_add
    (Velocity.integrable_coeff G u hs hq hT true false i)).fun_add
    (Velocity.integrable_coeff G u hs hq hT false false i)

theorem integrable_remainder (t b : ℝ) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => remainder G u t b s x i) ν := by
  refine ((integrable_factor_mul G u hs hq hT i).indicator (measurable_J G u t b hs i)).congr ?_
  refine ae_of_all _ fun x => ?_
  by_cases h : J G u t b s x i <;> simp [Set.indicator,remainder,h]

theorem integrable_weighted (t b : ℝ) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p k : Bool) :
    Integrable (Word.weighted G s p k (cutoff G u t b s p k)) ν := by
  refine integrable_finsetSum _ fun i _ => ?_
  refine ((Velocity.integrable_term G u hs hq hT p k i).indicator
    (measurable_J G u t b hs i).compl).congr ?_
  refine ae_of_all _ fun x => ?_
  by_cases h : J G u t b s x i <;> simp [Set.indicator,cutoff_record,h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
