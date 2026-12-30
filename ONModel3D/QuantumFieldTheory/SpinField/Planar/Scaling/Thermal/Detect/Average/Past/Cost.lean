module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of one old window at the current boundary, and of two old
windows in one distance class, in powers of the ratio of the radii,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Past

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics NonGaussian Qualification
open NonGaussian.Threshold (axial)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {ω : t.Ω U} {z : t.Stops U} {i u v l : ℕ} {b : ↥(t.B U)}

theorem height_nonneg (j : ℕ) : 0 ≤ t.height j :=
  mul_nonneg (Nat.cast_nonneg j) t.resolution.width.le

theorem height_mono {j m : ℕ} (h : j ≤ m) : t.height j ≤ t.height m :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) t.resolution.width.le

theorem height_succ (j : ℕ) : t.height (j+1) = t.height j + step t.J := by
  unfold height
  push_cast
  ring

theorem height_unit : t.height t.f ≤ 1 := t.stop.unit

theorem strength_sq (u : ℕ) :
    t.strength u ^ 2 ≤ 1 / Threshold.axial ν (Scale.radius t.r N (t.height u + t.σ)) := by
  have hg := Row.axial_pos t.resolution.growth.free (Scale.radius t.r N (t.height u + t.σ))
  have hs := t.resolution.reserve
  have ho : omega t.α (step t.J) N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos t.size.one (by linarith)
  have h₀ := (omega_pos t.resolution.pos t.α (step t.J)).le
  rw [strength, trialWeight, div_pow, Scale.leg_sq t.resolution.growth.free]
  exact div_le_div_of_nonneg_right (pow_le_one₀ h₀ ho) hg.le

theorem axial_drop {m n : ℕ} (hmn : m ≤ n) :
    Threshold.axial ν n ≤ t.C * Threshold.axial ν m := by
  have a := t.resolution.growth
  exact (a.free.axial_antitone hmn).trans
    (le_mul_of_one_le_left (a.free.axial_nonneg m) a.constant)

/-- One old window against the boundary, per center. -/
theorem boundary_cost (hf : step t.J ≤ tolerance t.α) (hi : i < t.f)
    (hg : t.height u + separation t.α ≤ t.height i) :
    N^tolerance t.α * (1 + t.crowd u (t.height (i+1))) *
      (t.strength u ^ 2 * Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ)))) ≤
        2 * N^(-(separation t.α / 2)) := by
  obtain ⟨hh, hs, hsh, hsep⟩ := fine t hf
  have hp := separation_pos t
  have hn := t.size.one
  have h₀ := height_nonneg t u
  have hx : t.height i ≤ 1 := (height_mono t hi.le).trans (height_unit t)
  have hr : 1 ≤ Scale.radius t.r N (t.height i - t.σ) :=
    radius_pos t.resolution.inner hn (by linarith)
  obtain ⟨e₁, e₂⟩ := boundary_exponent t h₀ hg hx (height_succ t i) (height_mono t hi) hf
  have hc : t.strength u ^ 2 * Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ))) ≤
      N^(Q ν t.r N (t.height u + t.σ) - Q ν t.r N (t.height i - t.σ)) := by
    rw [max_eq_right hr, Scale.Q_power t.resolution.growth.free t.resolution.large]
    refine (mul_le_mul_of_nonneg_right (strength_sq t u)
      (Row.axial_pos t.resolution.growth.free _).le).trans (le_of_eq ?_)
    rw [one_div_mul_eq_div]
  have hcr := crowd_nonneg t u (t.height (i+1))
  have hτ : 0 < N^tolerance t.α := Real.rpow_pos_of_pos t.resolution.pos _
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [crowd_eq, mul_assoc, add_mul, one_mul, ← Real.rpow_add t.resolution.pos, mul_add,
    ← Real.rpow_add t.resolution.pos, ← Real.rpow_add t.resolution.pos, two_mul]
  have ht : tolerance t.α = separation t.α / 128 := rfl
  refine add_le_add ?_ ?_ <;> refine Real.rpow_le_rpow_of_exponent_le hn ?_
  · rw [ht]
    linarith
  · rw [ht]
    linarith

/-- Two old windows, per pair in one class. -/
theorem pair_cost (hf : step t.J ≤ tolerance t.α) (hi : i < t.f) {y : ℝ}
    (hy : y ≤ 1)
    (hy₁ : t.height u + t.σ ≤ y) (hy₂ : t.height v + t.σ ≤ y) (hl : l ≤ i+1)
    (hxy : t.height l - step t.J ≤ y)
    (hg : separation t.α ≤ y - t.height u + 3 * step t.J ∨
      separation t.α ≤ y - t.height v + 3 * step t.J) :
    N^(2 * tolerance t.α) * (1 + t.crowd u (t.height l) + t.crowd v (t.height l) +
      t.crowd u (t.height (i+1)) * t.crowd v (t.height l)) *
        N^((Q ν t.r N (t.height u + t.σ) - Q ν t.r N y) +
          (Q ν t.r N (t.height v + t.σ) - Q ν t.r N y)) ≤ 4 * N^(-(separation t.α / 2)) := by
  obtain ⟨hh, hs, hsh, hsep⟩ := fine t hf
  have hp := separation_pos t
  have hn := t.size.one
  obtain ⟨e₁, e₂, e₃, e₄⟩ := pair_exponent t (height_nonneg t u) (height_nonneg t v) hy
    hy₁ hy₂ (height_nonneg t l) hxy (height_mono t hl) (height_mono t hi) hg hf
  have ht : tolerance t.α = separation t.α / 128 := rfl
  have hN := t.resolution.pos
  simp only [crowd_eq]
  rw [← Real.rpow_add hN, mul_assoc, add_mul, add_mul, add_mul, one_mul, ← Real.rpow_add hN,
    ← Real.rpow_add hN, ← Real.rpow_add hN, mul_add, mul_add, mul_add, ← Real.rpow_add hN,
    ← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
  have hb {e : ℝ} (he : e ≤ -(separation t.α) + 17 * step t.J) :
      N^(2 * tolerance t.α + e) ≤ N^(-(separation t.α / 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    rw [ht]
    linarith
  have h₁ := hb e₁
  have h₂ := hb e₂
  have h₃ := hb e₃
  have h₄ := hb e₄
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past
end
