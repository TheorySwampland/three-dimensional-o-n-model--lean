module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The complete binary record at one site is a measurable embedding of the circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Angle (bin)

def code (x : Spin 2) (k : ℕ) := digit k x

theorem code_bins {x y : Spin 2} (h : code x = code y) (k : ℕ) :
    bin k (coordinate x) = bin k (coordinate y) := by
  induction k with
  | zero =>
    simp only [bin,pow_zero,one_mul,Nat.floor_eq_zero.mpr (Angle.unit x).2,
      Nat.floor_eq_zero.mpr (Angle.unit y).2]
  | succ k ih =>
    have he : Angle.bit k (coordinate x) = Angle.bit k (coordinate y) := congrFun h k
    have h₁ := Angle.parent k (coordinate x)
    have h₂ := Angle.parent k (coordinate y)
    simp only [Angle.bit,decide_eq_decide] at he
    omega

theorem code_le {x y : Spin 2} (h : code x = code y) : coordinate x ≤ coordinate y := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(coordinate x-coordinate y))
    (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ (sub_pos.mpr hlt),mul_sub] at hk
  have hx : (2:ℝ)^k*coordinate x < (bin k (coordinate x) : ℝ)+1 := Nat.lt_floor_add_one _
  rw [code_bins h] at hx
  have hy : (bin k (coordinate y) : ℝ) ≤ (2:ℝ)^k*coordinate y :=
    Nat.floor_le (mul_nonneg (by positivity) (Angle.unit y).1)
  linarith only [hx,hy,hk]

theorem code_embedding : MeasurableEmbedding code := by
  refine (show Measurable code from Measurable.of_eval fun _ => measurable_digit _).measurableEmbedding ?_
  intro x y h
  apply XY.point.injective
  rw [← Angle.recover x,← Angle.recover y,le_antisymm (code_le h) (code_le h.symm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
