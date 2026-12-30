module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
import Mathlib.Tactic.Linarith

/-! The retained centers within a given distance of a center, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location location_block separated cell cell_iff corner)
open NonGaussian.Encounter (mem_cube)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}

/-- Retained centers within the distance r N^x. -/
def around (ω : t.Ω U) (b : ↥(t.B U)) (x : ℝ) :=
  (t.selected ω).filter fun a => dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) ≤ t.r * N^x

theorem nearby_eq (ω : t.Ω U) (z : t.Stops U) (u : ℕ) (b : ↥(t.B U)) (x : ℝ) :
    t.nearby ω z u b x = (t.around ω b x).filter fun a => a ∈ t.alive u z := by
  ext a
  simp only [nearby,around,mem_filter,mem_inter]
  tauto

theorem side_positive : 0 < t.k := t.size.side_pos

private theorem quotient_near {x y q : ℤ} {n : ℕ} (hq : 0 < q) (h : |x-y| < (n+1)*q) :
    |x/q - y/q| ≤ n + 1 := by
  have h₁ := Int.mul_ediv_add_emod x q
  have h₂ := Int.mul_ediv_add_emod y q
  have h₃ := Int.emod_nonneg x hq.ne'
  have h₄ := Int.emod_lt_of_pos x hq
  have h₅ := Int.emod_nonneg y hq.ne'
  have h₆ := Int.emod_lt_of_pos y hq
  obtain ⟨h₇,h₈⟩ := abs_lt.mp h
  rw [abs_le]
  constructor
  · by_contra hn
    have := mul_le_mul_of_nonneg_left (show x/q - y/q ≤ -(n+1) - 1 by omega) hq.le
    linarith only [this,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  · by_contra hn
    have := mul_le_mul_of_nonneg_left (show (n+1:ℤ) + 1 ≤ x/q - y/q by omega) hq.le
    linarith only [this,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem around_card (ω : t.Ω U) (b : ↥(t.B U)) (x : ℝ) :
    ((t.around ω b x).card : ℝ) ≤ (3 + 2 * (N^x / t.k))^3 := by
  have hr : 0 < t.r := t.size.positive
  have hk := t.side_positive
  have hr' : 0 < (t.r:ℝ) := Nat.cast_pos.mpr hr
  have hk' : 0 < (t.k:ℝ) := Nat.cast_pos.mpr hk
  have hx : 0 ≤ N^x / t.k := div_nonneg (Real.rpow_nonneg t.size.base.le _) hk'.le
  let n := ⌊N^x / t.k⌋₊
  have hc : (t.around ω b x).card ≤ (move b.val (box (n+1))).card := by
    refine card_le_card_of_injOn Subtype.val (fun a ha => ?_) Subtype.val_injective.injOn
    have hd := (mem_filter.mp ha).2
    refine Bridge.in_cube.mpr ((dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun i => ?_)
    rw [← Geometry.location_block hr hk ω a,← Geometry.location_block hr hk ω b,Int.dist_eq]
    have hi := (dist_le_pi_dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) i).trans hd
    rw [Int.dist_eq] at hi
    have hq : (0:ℤ) < ((t.r*t.k:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos hr hk
    have hs : |Geometry.location t.r ω a i - Geometry.location t.r ω b i| < ((n:ℤ)+1)*((t.r*t.k:ℕ):ℤ) := by
      have h₁ := Nat.lt_floor_add_one (N^x / t.k)
      rw [div_lt_iff₀ hk'] at h₁
      have h₂ := hi.trans_lt (mul_lt_mul_of_pos_left h₁ hr')
      have h₃ : ((|Geometry.location t.r ω a i - Geometry.location t.r ω b i| : ℤ):ℝ) <
          ((((n:ℤ)+1)*((t.r*t.k:ℕ):ℤ) : ℤ):ℝ) := by
        push_cast
        refine lt_of_lt_of_eq (by simpa using h₂) ?_
        ring
      exact_mod_cast h₃
    exact_mod_cast quotient_near hq hs
  rw [move,card_map,PhaseDiagram.Pressure.box_card] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith only [Nat.floor_le hx]

theorem ratio_cube (x : ℝ) : (N^x / t.k)^3 ≤ N^(t.δ - 3 + 3*x) := by
  have hn := t.size.base
  have h := t.size.side_cube.1
  rw [div_pow,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr t.side_positive) 3)]
  have he : (N^x)^3 = N^(t.δ-3+3*x) * N^(3-t.δ) := by
    rw [← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)

theorem around_all (ω : t.Ω U) (b : ↥(t.B U)) (x : ℝ) :
    ((t.around ω b x).card : ℝ) ≤ 125 * (1 + N^(t.δ - 3 + 3*x)) := by
  have hq : 0 ≤ N^x / t.k := div_nonneg (Real.rpow_nonneg t.size.base.le _) (Nat.cast_nonneg _)
  refine (t.around_card ω b x).trans ?_
  have h₃ := t.ratio_cube x
  rcases le_total (N^x / t.k) 1 with h | h
  · have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 3 + 2 * (N^x / t.k))
      (by linarith only [h] : 3 + 2 * (N^x / t.k) ≤ 5) 3
    linarith only [h₁,Real.rpow_nonneg t.size.base.le (t.δ-3+3*x)]
  · have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 3 + 2 * (N^x / t.k))
      (by linarith only [h] : 3 + 2 * (N^x / t.k) ≤ 5 * (N^x / t.k)) 3
    rw [mul_pow] at h₁
    linarith only [h₁,h₃]

theorem around_large (ω : t.Ω U) (b : ↥(t.B U)) {x : ℝ} (hx : (t.k:ℝ) ≤ N^x) :
    ((t.around ω b x).card : ℝ) ≤ 125 * N^(t.δ - 3 + 3*x) := by
  have hk : 0 < (t.k:ℝ) := Nat.cast_pos.mpr t.side_positive
  have h : 1 ≤ N^x / t.k := (one_le_div hk).mpr hx
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 3 + 2 * (N^x / t.k))
    (by linarith only [h] : 3 + 2 * (N^x / t.k) ≤ 5 * (N^x / t.k)) 3
  rw [mul_pow] at h₁
  linarith only [h₁,t.ratio_cube x,t.around_card ω b x]

/-- Two different retained centers have at least the original distance. -/
theorem side_le (ω : t.Ω U) {a b : ↥(t.B U)} (ha : a ∈ t.selected ω) (hb : b ∈ t.selected ω)
    (hne : a ≠ b) {x : ℝ}
    (h : dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) ≤ t.r * N^x) : (t.k:ℝ) ≤ N^x := by
  have h₁ := (Geometry.separated t.size.positive t.side_positive ω ha hb hne).le.trans h
  rw [Nat.cast_mul] at h₁
  exact le_of_mul_le_mul_left h₁ (Nat.cast_pos.mpr t.size.positive)

theorem survival_le {u : ℕ} (hu : u ≤ t.f) : t.survival u ≤ 1 := by
  rw [← t.firstExit_tail hu]
  exact measureReal_le_one

theorem crowd_nonneg (u : ℕ) (x : ℝ) : 0 ≤ t.crowd u x :=
  mul_nonneg (Real.rpow_nonneg t.size.base.le _) (t.survival_pos u).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
