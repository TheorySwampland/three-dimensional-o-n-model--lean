module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The diameter parametrization of the sphere in os/contraction.md,
lines 118–126 and 142–166. The complex coordinate is the rotor and
the remaining real coordinate is one minus twice the interval variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open QuantumFieldTheory.SpinField.Critical.Charge
open Needle Multi

variable {N : ℕ+} {i j : Fin N}

def axisChord (a : Residual i j) : Chord (Transverse i j) where
  base := 0
  axis := EuclideanSpace.single a 1
  unit := by simp [EuclideanSpace.single, PiLp.norm_single]
  orth := inner_zero_left _
  inside := by simp

theorem axisChord_radius (a : Residual i j) : (axisChord a).radius = 1 := by
  simp [Chord.radius, axisChord]

theorem axisChord_point (a : Residual i j) (u : unitInterval) :
    ((axisChord a).point u).val a = 1 - 2 * u.val := by
  change (axisChord a).param u.val a = _
  rw [Chord.param, Chord.along, Chord.height, axisChord_radius]
  simp [axisChord, EuclideanSpace.single]

theorem axisChord_coord (h : i ≠ j) (a : Residual i j) (z : Rotor) :
    (chordSpin h (axisChord a) z).val i = (complexSpin z).re := by
  simpa [coord, axisChord_radius] using congrArg Complex.re (coord_chordSpin h (axisChord a) z)

theorem axisChord_height (h : i ≠ j) (a : Residual i j) (z : Rotor) :
    (chordSpin h (axisChord a) z).val a.val = 1 - 2 * z.1.val := by
  rw [chordSpin, joinSpin_other h _ _ a.val a.property.1 a.property.2]
  exact axisChord_point a z.1

theorem residual_subsingleton (hN : N.val = 3) (h : i ≠ j) : Subsingleton (Residual i j) := by
  have hc := sum_residual h (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hN, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat] at hc
  apply Fintype.card_le_one_iff_subsingleton.mp
  have hr : (Fintype.card (Residual i j) : ℝ) ≤ 1 := by linarith only [hc]
  exact_mod_cast hr

theorem axisChord_image (a : Residual i j) [Subsingleton (Residual i j)] (v : Disc i j) :
    ∃ u : unitInterval, (axisChord a).point u = v := by
  have hv : ‖v.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
  have ha : |v.val a| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ a).trans hv)
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  let u : unitInterval := ⟨(1 - v.val a) / 2, by constructor <;> linarith⟩
  refine ⟨u, Subtype.ext ?_⟩
  ext b
  rw [Subsingleton.elim b a, axisChord_point]
  dsimp only [u]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
