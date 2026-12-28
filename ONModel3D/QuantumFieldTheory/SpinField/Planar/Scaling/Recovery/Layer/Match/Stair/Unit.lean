module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison of the box susceptibility unit of the actual
smooth reader and the axial magnetic unit of the wall estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial axial_pos axial_antitone boxSum_pos)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Band.Tree (combine width_combine)
open Letter
open Letter.Bump (unit scale_pos)

variable {ν : State} {α C : ℝ} {l d : ℕ}

theorem unit_eq (ν : State) (l : ℕ) : unit ν l 1 = Bump.scale ν l / (width l:ℝ)^3 := by
  have h := Letter.Bump.volume_scale ν l 1
  change 1 * (Bump.scale ν l * (width l:ℝ)⁻¹ ^ 3) = _ at h
  rwa [one_mul,inv_pow,← div_eq_mul_inv,eq_comm] at h

theorem bounded_ratio (g : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d) (hu : d ≤ 3*l) :
    axial ν l / axial ν d ≤ C^2 * 3^2 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr : (d:ℝ)/l ≤ 3 := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
  exact (axial_ratio g hl hd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (sq_nonneg _))

theorem scale_bounds (g : Growth ν α C) (l : ℕ) :
    1 ≤ C * (Bump.scale ν l ^ 2 * axial ν l) ∧
    Bump.scale ν l ^ 2 * axial ν (width l) ≤ C := by
  have hc := g.constant_pos
  have hq := boxSum_pos g.free (width l)
  obtain ⟨h₁,h₂⟩ := g.volume (width_pos l)
  rw [Bump.scale,Real.sq_sqrt (by positivity)]
  constructor
  · have he := h₂.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (axial_antitone g.free (show l ≤ width l by
        unfold width; omega)) (by positivity)) hc.le)
    rw [div_mul_eq_mul_div,← mul_div_assoc,one_le_div hq]
    exact he
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  exact h₁

theorem axial_unit (g : Growth ν α C) (hl : 1 ≤ l) :
    1 / C ≤ Bump.scale ν l * leg ν l ∧ Bump.scale ν l * leg ν l ≤ 3*C^2 := by
  have hc := g.constant_pos
  have hp := scale_pos g.free l
  have hx := leg_pos g.free l
  have hy := axial_pos g.free (width l)
  have hlpos := axial_pos g.free l
  obtain ⟨hh,hu⟩ := scale_bounds g l
  have hh' := bounded_ratio g hl (show l ≤ width l by unfold width; omega)
    (show width l ≤ 3*l by unfold width; omega)
  constructor
  · rw [div_le_iff₀ hc]
    refine (sq_le_sq₀ zero_le_one (by positivity)).mp ?_
    rw [mul_pow,mul_pow,leg_sq g.free,one_pow,mul_comm _ (C^2)]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [g.constant] : C ≤ C^2) (by positivity))
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow,leg_sq g.free]
  calc
    _ = (Bump.scale ν l ^ 2 * axial ν (width l)) * (axial ν l / axial ν (width l)) := by
      field_simp
    _ ≤ C * (C^2 * 3^2) := mul_le_mul hu hh' (by positivity) hc.le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right g.constant (show 0 ≤ 9*C^3 by positivity)
      linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
