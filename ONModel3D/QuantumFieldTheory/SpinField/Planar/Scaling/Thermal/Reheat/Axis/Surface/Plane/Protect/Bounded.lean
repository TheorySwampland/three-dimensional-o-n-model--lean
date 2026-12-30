module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Nested

/-! Vacuum separation and dual cyclicity for bounded windows on the genuine plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Light.Plane (nested nested_le rectangle mem_rectangle)
open Ultra (operators)
open scoped ComplexInnerProductSpace

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht
local notation "τ" => time χ (nested_le U hW) ht
local notation "Ω" => origin χ (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Physical (shift shift_time shift_origin shift_zero shift_add away move_ball)
local notation "net" => localNet χ hV ht
local notation "tr[" u "]" => shift χ hW ht u
local notation "nullOn" => Kills χ hV ht

open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

theorem bounded {D : Set ℂ} (hd : Bornology.IsBounded D)
    {X : H →L[ℂ] H} (hX : X ∈ compactNet χ hV ht D) (hz : X Ω = 0) :
    X = 0 :=
  separating χ hW ht (Speed.Axial.axial χ hW ht) hd hX hz

theorem local_bounded {D : Set ℂ} (hd : Bornology.IsBounded D)
    {X : H →L[ℂ] H} (hX : X ∈ localNet χ hV ht D) (hz : X Ω = 0) :
    X = 0 :=
  bounded χ hW ht hd (localNet_le_compact χ hV ht D hX) hz

theorem dual_cyclic {D : Set ℂ} (hd : Bornology.IsBounded D) :
    Cyclic (localNet χ hV ht D).commutant Ω := by
  apply Lower.Splitting.cyclic_of_projection
  let A := localNet χ hV ht D
  apply local_bounded χ hW ht hd (A.sub_mem (A.one_mem) (projection_mem A Ω))
  rw [sub_apply,one_apply_eq_self,projection_fixed A Ω (home A Ω),sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect
end
