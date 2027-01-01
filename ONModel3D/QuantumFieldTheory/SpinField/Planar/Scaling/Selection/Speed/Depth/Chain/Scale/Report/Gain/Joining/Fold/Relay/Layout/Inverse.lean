module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Uniform
import Mathlib.Tactic.Ring

/-! Invert the measured Gram series around the actual physical gate.
The original real matrix supplies both the constant inverse and a
bound for the full inverse on the selected finite test radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open PowerSeries WordJet
open Meet.Graph (Entries inverse_radius inverse_difference)
open scoped Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {A G : Matrix κ κ ℝ}
    {F : Matrix κ κ Direction} {k : ℕ} {r δ ξ : ℝ}

theorem gram_inverse (hg : A * G = 1) (hu : Entries realNorm G 2)
    (he : Entries (testNorm k r) (A.map (C : ℝ →+* Direction) - F) ξ)
    (hs : (Fintype.card κ:ℝ)^2 * 2 * ξ ≤ 1/2)
    (hd : 16*(Fintype.card κ:ℝ)^2*ξ ≤ δ) :
    F * Arm.inverse F = 1 ∧ ∀ i j, testNorm k r (Arm.inverse F i j) ≤ 5 ∧
      testNorm k r (Arm.inverse F i j - C (G i j)) ≤ δ := by
  have hz : Entries realNorm (A - F.map (coeff 0)) ξ := by
    intro i j
    have hh := (coeff_le_radius realNorm k r (Nat.zero_le k)
      ((A.map (C : ℝ →+* Direction) - F) i j)).trans (he i j)
    simpa only [Matrix.sub_apply,Matrix.map_apply,pow_zero,mul_one,map_sub,
      coeff_zero_eq_constantCoeff_apply,constantCoeff_C] using hh
  have hi := (Arm.inverse_uniform (mul_eq_one_comm.mp hg) hu hz hs).1
  have hc : G.map (C : ℝ →+* Direction) * A.map C = 1 := by
    rw [← Matrix.map_mul,mul_eq_one_comm.mp hg]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : Entries (testNorm k r) (G.map C) 2 := by
    intro i j
    rw [Matrix.map_apply,testNorm,WordJet.radius_C]
    exact hu i j
  have hx : Entries (testNorm k r) (Arm.inverse F) 4 := by
    simpa only [show (2:ℝ)*2 = 4 by norm_num] using inverse_radius hi hc hb he hs
  have hp : Entries (testNorm k r) (G.map C) 4 :=
    fun i j => (hb i j).trans (by norm_num)
  have hl := inverse_difference (mul_eq_one_comm.mp hc) (mul_eq_one_comm.mp hi) hx hp he
  refine ⟨hi,fun i j => ⟨(hx i j).trans (by norm_num),?_⟩⟩
  exact (hl i j).trans ((le_of_eq (by ring)).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
