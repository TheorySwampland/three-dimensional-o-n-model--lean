module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import Mathlib.Tactic.FieldSimp

/-! A single density bound at radius nine times the window side pays
both the row sum and the conversion back to the original axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)

variable {β c : ℝ} {s B N : ℕ} {x y z : Site} {q : ↥(box N) → ℝ}

theorem normalize (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hc : 0 < c)
    (hd : c * boxDensity (XY.freeState β) (9*s) ≤ axial (XY.freeState β) (9*s)) :
    X β (2*s) / (box s).card ≤ (9^3/c) * axial (XY.freeState β) (9*s) ∧
      axial (XY.freeState β) s ≤ pointDecayConstant * (9^3/c) * axial (XY.freeState β) (9*s) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have he : X β (9*s) / (s:ℝ)^3 ≤ (9^3/c) * axial (XY.freeState β) (9*s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    change _ ≤ _ * (c * (X β (9*s) / (↑(9*s : ℕ) : ℝ)^3))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)
  constructor
  · have hv : (s : ℝ)^3 ≤ (box s).card := by exact_mod_cast cube_le_card_box s
    exact (div_le_div_of_nonneg_left (positive hb _).le (by positivity) hv).trans
      ((div_le_div_of_nonneg_right (mono hb (by omega : 2*s ≤ 9*s)) (by positivity)).trans he)
  · rw [mul_assoc pointDecayConstant]
    exact (Record.Axis.regular_upper (free_regular hb) hs).trans
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
        (mono hb (by omega : s ≤ 9*s)) (by positivity : 0 ≤ (s:ℝ)^3)).trans he)
        pointDecayConstant_pos.le)

/-- The same lower bound holds on every graph obtained by changing
the exterior radii, with no need for a limit in its volume. -/
theorem clear (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hq : Linear.Clear q z (11*(B*s))) (hc : 0 < c)
    (hd : c * boxDensity (XY.freeState β) (9*s) ≤ axial (XY.freeState β) (9*s))
    (hB : 6 ≤ B) (hdrop : 24 * axial (XY.freeState β) (B*s) ≤ axial (XY.freeState β) (9*s))
    (hx : x ∈ box (3*(B*s))) (hy : y ∈ box (3*(B*s))) :
    fraction (9^3/c) (6*B) / (pointDecayConstant * (9^3/c)) * axial (XY.freeState β) s ≤
      response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y) := by
  have hK : 0 < 9^3/c := by positivity
  have hP := pointDecayConstant_pos
  have hf := fraction_pos hK (6*B)
  obtain ⟨hm,hu⟩ := normalize hb hs hc hd
  refine le_trans ?_ (long hb hq (Nat.mul_le_mul_right s hB) hdrop hK hm
    (B := B) le_rfl hx hy)
  exact (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ fraction (9^3/c) (6*B) / (pointDecayConstant * (9^3/c)))).trans_eq (by
      rw [← mul_assoc,div_mul_cancel₀ _ (mul_pos hP hK).ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
