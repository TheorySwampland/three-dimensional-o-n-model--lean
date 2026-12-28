module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Face
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
import Mathlib.Tactic.Ring

/-!
# Exact normalization and large-width limit on the six face directions

At inverse width `1/R`, antipodal spins are separated by the physical
distance `2√2`. The corresponding power of this distance is explicit
when using the magnetic unit at that mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

namespace Face

/-- The magnetic prefactor for a pair at physical separation `2√2`. -/
def magneticFactor (Δ B : ℝ) : ℝ :=
  (16 * Real.pi * B / (3 * Δ)) * (2 * Real.sqrt 2) ^ (3 - 2 * Δ)

theorem magneticFactor_pos (hΔ : 0 < Δ) (hB : 0 < B) :
    0 < magneticFactor Δ B := by
  unfold magneticFactor
  positivity

theorem magneticFactor_scale (hΔ : 0 < Δ) (hB : 0 < B) (z : Spacing → Spacing)
    (R : ℕ+) :
    magneticFactor Δ B * templateScale Δ B z R =
      (z (inverseWidth R)).val ^ 2 / (R.val : ℝ) ^ 3 := by
  rw [templateScale_eq, magneticFactor, show 3 - 2 * Δ = -(2 * Δ - 3) by ring,
    Real.rpow_neg (by positivity)]
  have hg : 0 < (2 * Real.sqrt 2) ^ (2 * Δ - 3) := by positivity
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  field_simp
  ring

/-- A single signed entry normalizing the corresponding projected dyad. -/
def entry (k : Fin 3) (s : Bool) (T : Tensor) : Part → ℝ
  | .diagonal => -3 * T k k
  | .shear => 2 * direction s * T (axes k).1 (axes k).2

theorem entry_smul (k : Fin 3) (s : Bool) (T : Tensor) (c : Part) (a : ℝ) :
    entry k s (a • T) c = a * entry k s T c := by
  cases c <;> simp only [entry, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem entry_dyad (k : Fin 3) (s : Bool) (c : Part) :
    entry k s (tracelessComponent (dyad k s) c) c = 1 := by
  cases c <;> simp only [entry, tracelessComponent, component, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply, Matrix.trace_fin_three,
    Matrix.one_apply, smul_eq_mul, dyad, dyad_entry]
  all_goals
    fin_cases k <;> cases s <;>
      norm_num [axes, QFTInfra.CFT.axis, direction, Pi.single_apply]

end Face

theorem Calibrated.signedResponse_face_scaled (h : Calibrated ν Δ B z D)
    (hΔ : 0 < Δ) (hB : 0 < B) (c : Part) (R : ℕ+) (k : Fin 3) (s : Bool) :
    ((z (inverseWidth R)).val ^ 2 / (R.val : ℝ) ^ 3) •
        signedResponse D c (Face.observation R.val k s) =
      (Face.magneticFactor Δ B * D.coefficient c (template Δ B z R (polarization c))) •
        tracelessComponent (Face.dyad k s) c := by
  rw [← Face.magneticFactor_scale hΔ hB, signedResponse_of_scalar _ _ (Face.observation_scalar _ _ _),
    mul_smul, h.dualTensor_face c R k s, smul_smul]

theorem Calibrated.signedResponse_face_entry (h : Calibrated ν Δ B z D)
    (c : Part) (R : ℕ+) (k : Fin 3) (s : Bool) :
    templateScale Δ B z R *
      Face.entry k s (signedResponse D c (Face.observation R.val k s)) c =
        D.coefficient c (template Δ B z R (polarization c)) := by
  rw [← Face.entry_smul, signedResponse_of_scalar _ _ (Face.observation_scalar _ _ _),
    h.dualTensor_face c R k s, Face.entry_smul, Face.entry_dyad, mul_one]

theorem Calibrated.signedResponse_face_entry_pos (h : Calibrated ν Δ B z D)
    (hΔ : 0 < Δ) (hB : 0 < B) (c : Part) (R : ℕ+) (hR : D.cutoff ≤ R.val)
    (k : Fin 3) (s : Bool) :
    0 < Face.entry k s (signedResponse D c (Face.observation R.val k s)) c := by
  have hmul := h.signedResponse_face_entry c R k s
  obtain ⟨_, _, hc⟩ := h
  have hpos := (hc c).2.2.2.2.1 R hR
  rw [← hmul] at hpos
  exact pos_of_mul_pos_right hpos (templateScale_pos hΔ hB z R).le

theorem Calibrated.tendsto_face (h : Calibrated ν Δ B z D)
    (c : Part) (k : Fin 3) (s : Bool) :
    Tendsto (fun R : ℕ+ => (D.factor c R.val * templateScale Δ B z R) •
      signedResponse D c (Face.observation R.val k s)) atTop
        (𝓝 (tracelessComponent (Face.dyad k s) c)) := by
  have hl : Tendsto (fun R : ℕ+ =>
      D.coefficient c (template Δ B z R (polarization c)) * D.factor c R.val)
        atTop (𝓝 1) := by
    obtain ⟨_, _, hc⟩ := h
    exact (hc c).2.2.2.2.2.1
  have hsmul := hl.smul_const (tracelessComponent (Face.dyad k s) c)
  rw [one_smul] at hsmul
  refine hsmul.congr (fun R => ?_)
  rw [signedResponse_of_scalar _ _ (Face.observation_scalar _ _ _), mul_smul (D.factor c R.val),
    h.dualTensor_face c R k s, smul_smul, mul_comm]

theorem Calibrated.tendsto_magnetic_face (h : Calibrated ν Δ B z D)
    (hΔ : 0 < Δ) (hB : 0 < B) (c : Part) (k : Fin 3) (s : Bool) :
    Tendsto (fun R : ℕ+ =>
      ((z (inverseWidth R)).val ^ 2 * D.factor c R.val / (R.val : ℝ) ^ 3) •
        signedResponse D c (Face.observation R.val k s)) atTop
          (𝓝 (Face.magneticFactor Δ B • tracelessComponent (Face.dyad k s) c)) := by
  refine ((h.tendsto_face c k s).const_smul (Face.magneticFactor Δ B)).congr (fun R => ?_)
  rw [smul_smul, mul_comm (D.factor c R.val), ← mul_assoc, Face.magneticFactor_scale hΔ hB,
    div_mul_eq_mul_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
