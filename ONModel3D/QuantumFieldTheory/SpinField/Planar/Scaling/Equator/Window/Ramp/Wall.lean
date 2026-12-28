module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single terminal panel on the outer face. A crude bound
by the number of sites suffices for susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical StatisticalMechanics.PhaseDiagram Stress.Fixed.Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site}
    {J : Finset Site} {r : ℕ} {d : Rate} {N : ℝ}

theorem Ready.thick {w : ℝ} (h : Ready d r w N) (hw : 0 < w) : 1 ≤ w * r := by
  have hn : 1 ≤ N := by linarith [h.two]
  have hp : d.p ≠ 0 := by have := d.degree; omega
  have hr : N ≤ r := (le_self_pow₀ hn hp).trans h.radius
  apply (div_le_iff₀' hw).mp
  rcases le_total (1 / w) 1 with h'|h'
  · exact h'.trans (hn.trans hr)
  · exact (le_self_pow₀ h' hp).trans (h.width.trans hr)

theorem wall_count (n : ℕ) : (cubeWall n).card ≤ 24 * n ^ 2 + 2 := by
  cases n with
  | zero => simp [cubeWall]
  | succ n =>
    rw [cubeWall, Nat.succ_sub_one, card_sdiff_of_subset (Pressure.box_succ _),
      Pressure.box_card, Pressure.box_card]
    have he : (2 * (n + 1) + 1) ^ 3 = 24 * (n + 1) ^ 2 + 2 + (2 * n + 1) ^ 3 := by ring
    omega

namespace Gap

variable (g : Gap c r J)

def face := move c (cubeWall ⌊g.b * r⌋₊)

def screen (s : ℝ) : Panel := ⟨g.face, fun _ => s ^ 2⟩

theorem radii (h : 1 ≤ g.width * r) : ⌊g.a * r⌋₊ < ⌊g.b * r⌋₊ := by
  have ha : 0 ≤ g.a * r := mul_nonneg (by linarith [g.one]) (Nat.cast_nonneg _)
  have hx := Nat.floor_le ha
  have hy := Nat.lt_floor_add_one (g.b * r)
  unfold width at h
  have hh : (⌊g.a * r⌋₊ : ℝ) < ⌊g.b * r⌋₊ := by linarith only [h, hx, hy]
  exact_mod_cast hh

theorem face_subset (h : 1 ≤ g.width * r) : g.face ⊆ g.band := by
  have he := g.radii h
  unfold face band ball cubeWall move
  rw [map_sdiff]
  exact sdiff_subset_sdiff_right _ (by
    rw [map_subset_map]
    exact (monotone_nat_of_le_succ Pressure.box_succ) (by omega))

theorem screen_fits (h : Ready d r g.width N) :
    (g.screen (N ^ (16 * d.p))).Fits g.band (N ^ (32 * d.p)) := by
  refine ⟨g.face_subset (h.thick g.width_pos), fun i _ => ⟨sq_nonneg _, ?_⟩⟩
  change (N ^ (16 * d.p)) ^ 2 ≤ _
  rw [← pow_mul, show 16 * d.p * 2 = 32 * d.p by omega]

theorem face_count (hr : 1 ≤ (r : ℝ)) : (g.face.card : ℝ) ≤ 100 * r ^ 2 := by
  have hb : 0 ≤ g.b * r := mul_nonneg (by linarith [g.one, g.lt]) (Nat.cast_nonneg _)
  have he := (Nat.floor_le hb).trans (mul_le_mul_of_nonneg_right g.two (Nat.cast_nonneg _))
  have hk : ((⌊g.b * r⌋₊ : ℝ) ^ 2) ≤ (2 * (r:ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) he 2
  rw [face, move, card_map]
  apply (Nat.cast_le (α := ℝ) |>.mpr (wall_count _)).trans
  push_cast
  nlinarith

end Gap

theorem mass (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : 1 ≤ (r : ℝ)) (hn : 1 ≤ N) (hp : (r : ℝ) ≤ N ^ (4 * d.p)) :
    Real.sqrt (susceptibility ν r) ≤ 6 * N ^ (6 * d.p) := by
  have hz : 0 ≤ N := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ ∈ box r, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (abs_spinTwoPoint_le_one ν i)
    _ = (2 * (r : ℝ) + 1) ^ 3 := by simp [Pressure.box_card]
    _ ≤ (3 * N ^ (4 * d.p)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (6 * N ^ (6 * d.p)) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 4 * d.p * 3 = 6 * d.p * 2 by omega]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
