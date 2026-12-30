module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compute the tested moment in one fixed chart. Both insertion
weights and the two volume factors are explicit. Only the spatial
factor from the outer test remains at the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def physicalMoment (P : LengthPair) (t s ε : ℝ) (x : Point 2) (u : ℝ) (v : Point 2 → ℝ) :=
  exp (6 * t) * J s x u ^ 6 * probeFactor t s x u *
    ∫ w, movingGate s ε (lengthLog t s x u) w * (2 * (b t s x ⬝ᵥ w)) *
      carried P t s x u v w

def unitMoment (F : PairField) (d s ε ρ : ℝ) (q : Point 2) (u : ℝ) (v : Point 2 → ℝ) :=
  ∫ z, Cap.outside ε z * velocity ρ q z u * Cap.slope F d (s ^ (-(d / 2))) z v

variable {P : LengthPair} {t d s u : ℝ} {x : Point 2} {v : Point 2 → ℝ}

theorem change_moment (hd : d ≠ 0) (hs : 0 < s) (hu : 0 ≤ u)
    (hv : SmoothTest v) (hc : Carries P (mapped t s x u) (multiplier t s x u)) (ε : ℝ) :
    physicalMoment P t s ε x u v =
      s ^ 3 * unitMoment (unitField P d) d s ε 0 (atPoint s x) u v := by
  let g (z : Point 2) := Cap.outside ε z * velocity 0 (atPoint s x) z u *
    Cap.slope (unitField P d) d (s ^ (-(d / 2))) z v
  unfold physicalMoment
  rw [integral_chart (chartScale_pos t hs x) (atPoint s x) u (g := g) ?_]
  · rw [← mul_assoc, ← mul_assoc,
      probe_normalization t hs x hu]
    rfl
  intro z hz
  have hy : 2 * (b t s x ⬝ᵥ mapped t s x u z) = velocity 0 (atPoint s x) z u := by
    rw [mapped, ← physical_path t hs, physical_velocity t hs]
  dsimp only [g]
  rw [← mapped, movingGate_at t ε hs hz, hy]
  by_cases h : z = 0
  · subst z
    simp only [velocity_zero, path_origin, dotProduct_zero, zero_div, neg_zero, mul_zero, zero_mul]
  rw [carried_eq hd hs hv hc h hz]
  ring

theorem outer_scale (hs : 0 < s) (f : Point 2 → ℝ) :
    (∫ x, s ^ 3 * f (atPoint s x)) = s ^ (3 / 2 : ℝ) * ∫ q, f q := by
  have hr := Real.sqrt_pos.mpr hs
  have he : s ^ (3 / 2 : ℝ) = √s ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le]
    norm_num
  have h₀ : s ^ 3 = (√s ^ 3)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hs.le]
  unfold atPoint
  rw [integral_const_mul, Measure.integral_comp_smul,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point], abs_inv, abs_pow, abs_neg,
    abs_of_pos hr, smul_eq_mul, he, h₀]
  field_simp

theorem change_probe (hd : d ≠ 0) (hs : 0 < s) (hu : 0 ≤ u)
    {V : Point 2 → Point 2 → ℝ} (hv : ∀ q, SmoothTest (V q))
    (hc : ∀ x, Carries P (mapped t s x u) (multiplier t s x u)) (ε n : ℝ) :
    (∫ x, Cap.window n (atPoint s x) * physicalMoment P t s ε x u (V (atPoint s x))) =
      s ^ (3 / 2 : ℝ) *
        ∫ q, Cap.window n q * unitMoment (unitField P d) d s ε 0 q u (V q) := by
  rw [← outer_scale hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [change_moment hd hs hu (hv (atPoint s x)) (hc x) ε, mul_left_comm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
