module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Bend.Rate
import Mathlib.Tactic.Module

/-! Split the transported tangent into the three weights
of the bend generator. Only a raising operator remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter Set
open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter (Levels layer)
open WallFilter.Ray (lower raise bend)
open WallFilter.Cone (Rate dual fall)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {R e : ℝ} (hh : Heats J l p) (hs : Levels (unitRadial J l p))
local notation "Q" => unitRadial J l p
local notation "P" => WallFilter.Ray.plane J l p
local notation "F" => fall J l p
local notation "U" => WallFilter.Cone.rise J l p
local notation "E" => WallFilter.Cone.energy J p
local notation "D" => WallFilter.Cone.drive J l p
local notation "W" => bend J l p 1

open WallFilter.Cone

def opposite (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) :
    Module.End ℂ H := rise J l p - (2:ℝ) • energy J p + fall J l p

include hh hs

theorem stable (hx : x ∈ core Q) :
    F x ∈ core Q ∧ D x ∈ core Q ∧ opposite J l p x ∈ core Q := by
  have he := edge_core hh hs hx
  have hd := dilate_core hh hs hx
  have ha := energy_core hh hs hx
  have hf : F x ∈ core Q := (core Q).add_mem he hd
  exact ⟨hf,(core Q).sub_mem hf ha,(core Q).add_mem ((core Q).sub_mem
    ((core Q).sub_mem he hd) ((core Q).smul_of_tower_mem (2:ℝ) ha)) hf⟩

theorem weights (hx : x ∈ core Q) :
    bracket D F x = (1:ℝ) • F x ∧ bracket D (opposite J l p) x = (-1:ℝ) • opposite J l p x := by
  have h₁ := dilate_energy hh hs hx
  have h₂ := energy_edge hh hs hx
  have h₃ := dilate_edge hh hs hx
  rw [bracket_apply] at h₁ h₂ h₃
  constructor <;>
    simp only [bracket_apply,drive,opposite,fall,rise,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_sub,map_add,LinearMap.map_smul_of_tower]
  · rw [sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,LinearMap.neg_apply]
    module
  rw [sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,sub_eq_iff_eq_add.mp h₃,LinearMap.neg_apply]
  module

theorem bend_fall (hx : x ∈ core Q) : W (F x) = (2:ℝ) • F (W x) := by
  simpa only [one_add_one_eq_two,Real.rpow_one] using
    weight_bend hh hs F 1 (fun _ h => (stable hh hs h).1) (fun _ h => (weights hh hs h).1)
      hx zero_le_one

theorem bend_tangent (hx : x ∈ core Q) :
    W (tangent J l p x) = (2:ℝ) • U (W x) := by
  have h₁ := bend_fall hh hs hx
  have h₂ : W (D x) = D (W x) := by
    simpa only [Real.rpow_zero,one_smul] using weight_bend hh hs D 0
      (fun _ h => (stable hh hs h).2.1) (fun _ _ => by rw [bracket_apply,sub_self,zero_smul])
      hx zero_le_one
  have h₃ := weight_bend hh hs (opposite J l p) (-1) (fun _ h => (stable hh hs h).2.2)
    (fun _ h => (weights hh hs h).2) hx zero_le_one
  have ht : tangent J l p x = F x + (4:ℝ) • (opposite J l p x - D x) := by
    simp only [tangent,opposite,drive,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
    module
  rw [ht,map_add,ContinuousLinearMap.map_smul_of_tower,map_sub,h₁,h₂,h₃]
  simp only [one_add_one_eq_two,Real.rpow_neg_one,opposite,drive,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem pair_bend (hp : Branch p) (hx : x ∈ core Q) (hy : y ∈ core Q) :
    ⟪W x,W (tangent J l p y)⟫_ℂ = ⟪W (F x),W y⟫_ℂ := by
  have ha := bend_core hh hs hx zero_le_one
  have hb := bend_core hh hs hy zero_le_one
  have he := hp.edge_pair (core_common hh hs ha) (core_common hh hs hb)
  have hd := dilate_skew hh hs ha hb
  rw [bend_tangent hh hs hy,bend_fall hh hs hx,inner_smul_right_eq_smul,inner_smul_left_eq_smul]
  simp only [rise,fall,LinearMap.add_apply,LinearMap.sub_apply,inner_sub_right,inner_add_left,
    he,hd,sub_neg_eq_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
