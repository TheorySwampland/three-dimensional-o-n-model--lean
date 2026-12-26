module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Definition

/-! Exact cutoff inequalities, including the inverse-radius factor of passage-angle.md (1). -/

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

theorem ratio_nonneg (p : Bool) (x : Snapshot N V E) (i : Side E) :
    0 ≤ radius G p false x i / radius G p true x i :=
  div_nonneg (Velocity.radius_nonneg G _ _ _ _) (Velocity.radius_nonneg G _ _ _ _)

theorem factor_one (x : Snapshot N V E) (i : Side E) : 1 ≤ factor G x i :=
  (le_add_of_nonneg_right (ratio_nonneg G true x i)).trans
    (le_add_of_nonneg_right (ratio_nonneg G false x i))

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (u : E → ℝ) {t b s K : ℝ} {x : Snapshot N V E} {i : Side E}

theorem not_J (h : ¬ J G u t b s x i) :
    U G u s x i ≤ b⁻¹ ∧ ∀ p, floorSize t ≤ radius G p true x i := by
  simp only [J, not_or, not_lt] at h
  refine ⟨h.1,?_⟩
  rintro (_ | _)
  · exact h.2.2
  exact h.2.1

theorem factor_mul (s : ℝ) (x : Snapshot N V E) (i : Side E) :
    factor G x i * U G u s x i = U G u s x i +
      Velocity.coeff G u s true false x i + Velocity.coeff G u s false false x i := by
  simp only [factor, Velocity.coeff, Bool.false_eq_true, ↓reduceIte]
  ring

theorem remainder_nonneg (t b : ℝ) (hs : 0 < s) (x : Snapshot N V E) (i : Side E) :
    0 ≤ remainder G u t b s x i := by
  unfold remainder
  split
  · exact mul_nonneg (zero_le_one.trans (factor_one G x i)) (Velocity.U_nonneg G u hs x i)
  exact le_rfl

theorem cost_nonneg (hb : 0 < b) (hs : 0 < s) (x : Snapshot N V E) (i : Side E) :
    0 ≤ Difference.cost G u b s x i :=
  mul_nonneg (Velocity.U_nonneg G u hs x i)
    (le_min (Velocity.U_nonneg G u hs x i) (inv_pos.mpr hb).le)

theorem cost_eq (h : U G u s x i ≤ b⁻¹) :
    Difference.cost G u b s x i = U G u s x i ^ 2 := by
  change U G u s x i * min (U G u s x i) b⁻¹ = _
  rw [min_eq_left h, sq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
