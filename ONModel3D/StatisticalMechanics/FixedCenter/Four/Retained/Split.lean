module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Bound

/-! Separate the large-count event from each small radius. Each event retains both primed-to-unprimed ratios for the moment bound. -/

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

theorem remainder_le_split (t b : ℝ) (hs : 0 < s) (x : Snapshot N V E) (i : Side E) :
    remainder G u t b s x i ≤
      (if b⁻¹ < U G u s x i then factor G x i * U G u s x i else 0) +
        ∑ p, if radius G p true x i < floorSize t then factor G x i * U G u s x i else 0 := by
  have h := mul_nonneg (zero_le_one.trans (factor_one G x i)) (Velocity.U_nonneg G u hs x i)
  have h' (p : Bool) : 0 ≤ if radius G p true x i < floorSize t then factor G x i * U G u s x i
      else 0 := ite_nonneg h le_rfl
  rw [Fintype.sum_bool]
  by_cases hu : b⁻¹ < U G u s x i
  · rw [remainder, ite_eq_left (show J G u t b s x i from Or.inl hu), ite_eq_left hu]
    exact le_add_of_nonneg_right (add_nonneg (h' true) (h' false))
  rw [ite_eq_right hu, zero_add]
  by_cases ha : radius G true true x i < floorSize t
  · rw [remainder, ite_eq_left (show J G u t b s x i from Or.inr (Or.inl ha)), ite_eq_left ha]
    exact le_add_of_nonneg_right (h' false)
  by_cases hc : radius G false true x i < floorSize t
  · rw [remainder, ite_eq_left (show J G u t b s x i from Or.inr (Or.inr hc)), ite_eq_left hc]
    exact le_add_of_nonneg_left (h' true)
  simp [remainder,J,hu,ha,hc]

theorem remainder_le_threshold (t : ℝ) (hb : 0 < b) (hs : 0 < s) (x : Snapshot N V E)
    (i : Side E) :
    remainder G u t b s x i ≤
      (if b⁻¹ < U G u s x i then factor G x i * U G u s x i else 0) +
        b⁻¹ * ∑ p, if radius G p true x i < floorSize t then factor G x i else 0 := by
  have hp := zero_le_one.trans (factor_one G x i)
  by_cases hu : b⁻¹ < U G u s x i
  · rw [remainder, ite_eq_left (show J G u t b s x i from Or.inl hu), ite_eq_left hu]
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hb).le
      (sum_nonneg fun _ _ => ite_nonneg hp le_rfl))
  refine (remainder_le_split G u t b hs x i).trans (add_le_add_right ?_ _)
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  split
  · rw [mul_comm b⁻¹]
    exact mul_le_mul_of_nonneg_left (not_lt.mp hu) hp
  rw [mul_zero]

theorem integrable_large (b : ℝ) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    Integrable (fun x => if b⁻¹ < U G u s x i then factor G x i * U G u s x i else 0) ν := by
  have hm := measurableSet_lt (measurable_const (a := b⁻¹)) (Swing.continuous_U G u hs i).measurable
  refine ((integrable_factor_mul G u hs hq hT i).indicator hm).congr (ae_of_all _ fun x => ?_)
  by_cases h : b⁻¹ < U G u s x i <;> simp [Set.indicator,h]

theorem integrable_small (t : ℝ) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p : Bool) (i : Side E) :
    Integrable (fun x => if radius G p true x i < floorSize t then factor G x i * U G u s x i
      else 0) ν := by
  have hm := measurableSet_lt (continuous_radius G p true i).measurable
    (measurable_const (a := floorSize t))
  refine ((integrable_factor_mul G u hs hq hT i).indicator hm).congr (ae_of_all _ fun x => ?_)
  by_cases h : radius G p true x i < floorSize t <;> simp [Set.indicator,h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
