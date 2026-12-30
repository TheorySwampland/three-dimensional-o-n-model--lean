module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The reflection plane and the numbers of transfer steps used in
interchanging two insertions at a positive physical separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} {ρ a s δ L : ℝ}

/-- The transfer count has an error smaller than one. -/
theorem count_cast_bounds (t : ℕ → ℝ) (hs : 0 ≤ s) (i : ℕ) :
    (count t s i : ℝ) ≤ Real.exp (t i) / 2 * s ∧
      Real.exp (t i) / 2 * s < (count t s i : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

/-- A positive time extends past the reading by any fixed number of levels. -/
theorem Point.gap (X : Point U t ρ) (ht : Tendsto t U atTop) (hρ : 0 ≤ ρ)
    (hs : ρ < s) (n : ℕ) : ∀ᶠ i in U, X.radius i + n ≤ 2 * count t s i := by
  filter_upwards [X.size,scale_large ht ((n+2)/(s-ρ))] with i hi h
  rw [div_le_iff₀ (sub_pos.mpr hs)] at h
  have h₁ : (X.radius i : ℝ) + n ≤ 2 * count t s i := by
    linarith only [hi,h,(count_cast_bounds t (hρ.trans hs.le) i).2]
  exact_mod_cast h₁

/-- The displaced reading lies inside the larger wall. -/
theorem Point.gap_inside (X : Point U t ρ) (hs : 0 ≤ s) (hδ : ρ+s < δ) (i : ℕ)
    (hi : (X.radius i : ℝ) ≤ ρ * Real.exp (t i)) :
    X.radius i + 2 * count t s i ≤ ⌊δ * Real.exp (t i)⌋₊ := by
  refine Nat.le_floor ?_
  push_cast
  linarith only [hi,(count_cast_bounds t hs i).1,mul_lt_mul_of_pos_right hδ (Real.exp_pos (t i))]

theorem wall_outer (t : ℕ → ℝ) (hδ : 0 ≤ δ) (ha : 64*δ < a) (i : ℕ) :
    32 * ⌊δ * Real.exp (t i)⌋₊ ≤ count t a i := by
  refine Nat.le_floor ?_
  push_cast
  have h : (⌊δ * Real.exp (t i)⌋₊ : ℝ) ≤ δ * Real.exp (t i) := Nat.floor_le (by positivity)
  linarith only [h,mul_lt_mul_of_pos_right ha (Real.exp_pos (t i))]

theorem wall_front (t : ℕ → ℝ) (hδ : 0 ≤ δ) (hL : 16*δ < L) (side : Bool) (i : ℕ) :
    16*(⌊δ * Real.exp (t i)⌋₊ : ℤ) ≤ (if side then front t L side i else -front t L side i) := by
  have h : (⌊δ * Real.exp (t i)⌋₊ : ℝ) ≤ δ * Real.exp (t i) := Nat.floor_le (by positivity)
  have he : 16*(⌊δ * Real.exp (t i)⌋₊ : ℤ) < ⌈L * Real.exp (t i)⌉ := by
    refine Int.lt_ceil.mpr ?_
    push_cast
    linarith only [h,mul_lt_mul_of_pos_right hL (Real.exp_pos (t i))]
  cases side <;> simp only [front,Bool.false_eq_true,ite_true,ite_false] <;> omega

/-- The error in the two heat times costs at most a fixed multiple of their ratio. -/
theorem count_ratio (ht : Tendsto t U atTop) (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ i in U, (4*(count t s i : ℝ)+2)/count t a i ≤ 5*s/a := by
  filter_upwards [scale_large ht ((2*a+5*s)/(s*a/2))] with i hi
  rw [div_le_iff₀ (by positivity)] at hi
  have hu := (count_cast_bounds t hs.le i).1
  have hv := (count_cast_bounds t ha.le i).2
  have h : (4*(count t s i : ℝ)+2)*a < 5*s*count t a i := by
    linarith only [hi,mul_le_mul_of_nonneg_right hu ha.le,mul_lt_mul_of_pos_right hv hs]
  have h₀ : (0:ℝ) < count t a i := by
    have hx : 0 < 5*s*count t a i := lt_trans (by positivity) h
    exact pos_of_mul_pos_right hx (by positivity)
  exact (div_le_div_iff₀ h₀ ha).mpr h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
