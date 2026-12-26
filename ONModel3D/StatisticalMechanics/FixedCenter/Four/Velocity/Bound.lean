module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Identity
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Coefficient

/-! Bounds on each phase coefficient. Primary terms retain the corresponding full radius denominator, while cross terms are bounded by a constant times the terminal response. -/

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

variable {s K : ℝ} {x : Snapshot N V E}

theorem radius_nonneg (p l : Bool) (x : Snapshot N V E) (i : Side E) :
    0 ≤ radius G p l x i := by
  cases p <;> exact norm_nonneg _

theorem radius_le (hq : Flow.Bounded K x.1) (p l : Bool) (i : Side E) :
    radius G p l x i ≤ if p then 1 else K := by
  cases p
  · exact hq _
  exact Elevate.norm_A G _ _ _

theorem radius_mul_le (hq : Flow.Bounded K x.1) (p : Bool) (i : Side E) :
    radius G p false x i * radius G (!p) true x i ≤ K := by
  have h := mul_le_mul (radius_le G hq p false i) (radius_le G hq (!p) true i)
    (radius_nonneg G _ _ _ _) ((radius_nonneg G _ _ _ _).trans (radius_le G hq p false i))
  cases p <;> simpa only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    mul_one, one_mul] using h

theorem radius_mul (p : Bool) (x : Snapshot N V E) (i : Side E) :
    radius G p true x i * radius G (!p) true x i = G.amp x.1 true i := by
  rw [Rotation.amp_eq]
  cases p
  · exact mul_comm _ _
  rfl

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ)

theorem U_nonneg (hs : 0 < s) (x : Snapshot N V E) (i : Side E) :
    0 ≤ U G t s x i :=
  Leaf.terminal_nonneg _ _ (Flow.amp_nonneg G x.1) t hs (fun _ => norm_nonneg _) i

theorem W_nonneg (hs : 0 < s) (x : Snapshot N V E) (i : Side E) :
    0 ≤ W G t s x i :=
  Leaf.central_nonneg _ _ (Flow.amp_nonneg G x.1) t hs (fun _ => norm_nonneg _) i

theorem coeff_nonneg (hs : 0 < s) (p k : Bool) (x : Snapshot N V E) (i : Side E) :
    0 ≤ coeff G t s p k x i := by
  have hu := U_nonneg G t hs x i
  unfold coeff
  split
  · exact mul_nonneg (mul_nonneg hs.le (div_nonneg (add_nonneg hu (W_nonneg G t hs x i))
      (norm_nonneg _))) (mul_nonneg (radius_nonneg G _ _ _ _) (radius_nonneg G _ _ _ _))
  exact mul_nonneg hu (div_nonneg (radius_nonneg G _ _ _ _) (radius_nonneg G _ _ _ _))

theorem primary_bound (hs : 0 < s) (hq : Flow.Bounded K x.1) (p : Bool) (i : Side E) :
    |coeff G t s p false x i| ≤ U G t s x i * ((if p then 1 else K) / radius G p true x i) := by
  rw [abs_of_nonneg (coeff_nonneg G t hs _ _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (radius_le G hq p false i) (radius_nonneg G _ _ _ _))
    (U_nonneg G t hs x i)

theorem shifted_bound (hs : 0 < s) (hK : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p : Bool) (i : Side E) :
    |coeff G t s p true x i| ≤ 4 * (s*K) * U G t s x i := by
  have hu := U_nonneg G t hs x i
  have hw : W G t s x i ≤ U G t s x i :=
    (Difference.slope_order G t hs hK hq hT i).2
  have ht := (Difference.pos_of_box G hT i)
  have h₁ : (U G t s x i + W G t s x i) / G.T x.1 s x.2 true i ≤ 4 * U G t s x i := by
    rw [div_le_iff₀ ht]
    linarith only [hw, mul_le_mul_of_nonneg_left (hT i).1 hu]
  rw [abs_of_nonneg (coeff_nonneg G t hs _ _ _ _), coeff, ite_eq_left rfl]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hs.le) (radius_mul_le G hq p i)
    (mul_nonneg (radius_nonneg G _ _ _ _) (radius_nonneg G _ _ _ _)) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
