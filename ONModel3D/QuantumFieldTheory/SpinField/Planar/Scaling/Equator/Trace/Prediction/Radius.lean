module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Scale
import Mathlib.Tactic.Linarith

/-! # Integer radii at fixed fractions of the exterior scale

The separation only needs to dominate a fixed positive fraction of
the reference distance. No limit for their ratio is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

variable {N R : ℕ → ℕ} {u v : ℝ} {d : ℕ}

def Reach (N : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ᶠ j in atTop, j+1 ≤ N j * d

def Shrinks (R N : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ j in atTop, d * R j ≤ N j

def radius (N : ℕ → ℕ) (u : ℝ) (j : ℕ) := ⌊u * (N j:ℝ)⌋₊

theorem Reach.grows (h : Reach N) : Tendsto N atTop atTop := by
  obtain ⟨d,hd⟩ := h
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hd,eventually_ge_atTop (k*d)] with j hj hj'
  by_contra! hh
  have hh' := Nat.mul_le_mul_right d hh.le
  omega

theorem Reach.positive (h : Reach N) (hu : 0 < u) :
    ∀ᶠ j in atTop, 0 < radius N u j := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/u)
  filter_upwards [h.grows.eventually_ge_atTop k] with j hj
  refine Nat.le_floor ?_
  rw [Nat.cast_one]
  exact (div_le_iff₀' hu).mp (hk.le.trans (Nat.cast_le.mpr hj))

theorem Reach.fraction (h : Reach N) (hu : 0 < u) : Reach (radius N u) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/u)
  obtain ⟨d,hd⟩ := h
  refine ⟨a*d,?_⟩
  have hp := Reach.positive (N := N) ⟨d,hd⟩ hu
  filter_upwards [hd,hp] with j hj hj'
  refine hj.trans ?_
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have hx : (1:ℝ) ≤ (radius N u j:ℝ) := by exact_mod_cast hj'
  have hh : u * N j < (radius N u j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hy := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hu).mp ha).le (by positivity :
    (0:ℝ) ≤ radius N u j)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ hu
  linarith only [hx,hh,hy]

theorem Shrinks.inside (h : Shrinks R N) (hu : 0 < u) :
    ∀ᶠ j in atTop, R j ≤ radius N u j := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/u)
  filter_upwards [h k] with j hj
  have hx : (k:ℝ) * R j ≤ N j := by exact_mod_cast hj
  apply Nat.le_floor
  linarith only [mul_le_mul_of_nonneg_left hx hu.le,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ hu).mp hk).le (Nat.cast_nonneg (α := ℝ) (R j))]

theorem multiply_radius (N : ℕ → ℕ) (hu : 0 ≤ u) (h : d * u ≤ v) (j : ℕ) :
    d * radius N u j ≤ radius N v j := by
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)).trans ((mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
