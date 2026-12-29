module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Use the measured odd dilation before taking the lattice limit.
The first and cancelled charges spend distinct radial powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def costFactor (C Δ β : ℝ) :=
  Stair.allowance C 2 * ((2:ℝ)^(Δ+β))^2

theorem costFactor_nonneg (C Δ β : ℝ) : 0 ≤ costFactor C Δ β :=
  mul_nonneg (Stair.allowance_nonneg ..) (sq_nonneg _)

variable {ν : State} {α C K P R V a Δ : ℝ} {l m : ℕ} {s : Spacing}

theorem change_unit (g : Growth ν α C) (hl : 1 ≤ l)
    (hz : |Stair.multiplier ν m l ((width m:ℝ)^Δ)| ≤ 2)
    (hs : (s.val^2)⁻¹ ≤ 2 * width m) (β : ℝ) (hp : 0 ≤ Δ+β) :
    (axial ν (width m*l) / axial ν l) / ((width m:ℝ)^β)^2 ≤
      costFactor C Δ β * (s.val^(2*Δ + 2*β))^2 := by
  have hu := width_pos m
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr hu
  have hd := axial_pos g.free (width m*l)
  have hh := axial_pos g.free l
  have hb := Stair.multiplier_bound g hl hz
  rw [← mul_div_assoc,le_div_iff₀ hd] at hb
  calc
    _ ≤ Stair.allowance C 2 * (((width m:ℝ)^(Δ+β))⁻¹)^2 := by
      rw [Real.rpow_add hw,inv_pow,mul_pow,← div_eq_mul_inv]
      have hx := Real.rpow_pos_of_pos hw Δ
      have hy := Real.rpow_pos_of_pos hw β
      field_simp
      linarith only [hb]
    _ ≤ _ := by
      rw [costFactor,mul_assoc,← mul_pow,← mul_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (exponent hu hs hp) 2)
        (Stair.allowance_nonneg ..)

theorem charges (g : Growth ν α C) (hl : 1 ≤ l) (hΔ : 0 ≤ Δ)
    (hz : |Stair.multiplier ν m l ((width m:ℝ)^Δ)| ≤ 2)
    (hs : (s.val^2)⁻¹ ≤ 2 * width m)
    (hP : 0 ≤ P)
    (h : WallBound betaChi (Collar.localLaw 0 (width m*l)) ν (box l) (box (width m*l))
      (K * leg ν (width m*l) / leg ν l) (P * cost ν l (width m*l)))
    {w : Site → ℝ} (hw : Profile ν l a V w)
    {F : Fin 2 → Ω → ℝ} (hf : VectorTest (box l) F) (hB : ∀ σ, |F 0 σ| ≤ 1)
    (hp : 0 < response betaChi (box (width m*l)) (Match.magnetic (box l) w))
    (hr : |ratio betaChi (box (width m*l)) F (Match.magnetic (box l) w)| ≤ R) :
    let D := box (width m*l)
    let c := ratio betaChi D F (Match.magnetic (box l) w)
    (∫ σ, wall betaChi D (F 0) σ ^ 2 ∂ν.toMeasure) ≤
      (near C K P * costFactor C Δ 0) * (s.val^(2*Δ))^2 ∧
    (∫ σ, wall betaChi D
      (Match.residual F (Match.magnetic (box l) w) c 0) σ ^ 2 ∂ν.toMeasure) ≤
      (far C V R P * costFactor C Δ α) * (s.val^(2*Δ + 2*α))^2 := by
  have hg := g.constant_pos
  obtain ⟨hn,hf⟩ := budget g hl (width_pos m) hP h hw hf hB hp hr
  have hd := change_unit g hl hz hs 0 (by simpa)
  rw [Real.rpow_zero,one_pow,div_one,mul_zero,add_zero] at hd
  refine ⟨hn.trans ?_,hf.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by unfold near; positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (change_unit g hl hz hs α (add_nonneg hΔ g.pos.le))
    (by unfold far; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
