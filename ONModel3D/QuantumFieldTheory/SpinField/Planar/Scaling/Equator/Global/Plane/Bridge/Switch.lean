module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation

/-! # A reversible one-digit rotation preserving the full exterior record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace BitTurn

def displacement (k : ℕ) (b : Bool) := if b then -Angle.step k else Angle.step k

def rotate (i : Bit) (b : Bool) (p : Site) : Rot 2 :=
  if p = place i.1 then XY.spinMul (Circle.exp (-(2*Real.pi*displacement i.2 b)))
  else LinearIsometryEquiv.refl ℝ _

theorem switch_digit (k : ℕ) (b : Bool) (v : Spin 2) (hv : digit k v = b) :
    digit k (Angle.turn (displacement k b) v) = (!b) ∧
      ∀ j ≠ k, digit j (Angle.turn (displacement k b) v) = digit j v := by
  cases b
  · exact Angle.raise hv
  exact Angle.lower hv

theorem effect (i : ↥s) (b : Bool) (σ : Config) (hb : word σ i = b) (j : Bit) :
    word (turn (area s) (rotate i b) σ) j =
      if j = i.val then (!b) else word σ j := by
  have hq : turn (area s) (rotate i b) σ (place i.val.1) =
      Angle.turn (displacement i.val.2 b) (σ (place i.val.1)) := by
    rw [turn,ite_eq_left (in_area i),rotate,ite_eq_left rfl]
    rfl
  have hm := switch_digit _ _ _ (show digit i.val.2 (σ (place i.val.1)) = b from hb)
  by_cases hj : j = i.val
  · subst j
    rw [ite_eq_left rfl,word,hq]
    exact hm.1
  rw [ite_eq_right hj,word,word]
  by_cases h : j.1 = i.val.1
  · rw [h,hq]
    exact hm.2 _ fun hh => hj (Prod.ext h hh)
  have he : place j.1 ≠ place i.val.1 := fun hh => h (place_inj hh)
  unfold turn
  rw [rotate,ite_eq_right he]
  split <;> rfl

theorem cancel (i : ↥s) (b : Bool) (σ : Config) :
    turn (area s) (rotate i (!b)) (turn (area s) (rotate i b) σ) = σ := by
  funext p
  by_cases hp : p ∈ area s
  · simp only [turn,ite_eq_left hp]
    by_cases he : p = place i.val.1
    · simp only [rotate,ite_eq_left he]
      apply XY.point.injective
      rw [XY.point_rotate,XY.point_rotate,← mul_assoc,← Circle.exp_add]
      have ht : -(2 * Real.pi * displacement i.val.2 (!b)) +
          -(2 * Real.pi * displacement i.val.2 b) = 0 := by
        cases b <;> simp [displacement]
      rw [ht,Circle.exp_zero,one_mul]
    simp only [rotate,ite_eq_right he]
    rfl
  simp only [turn,ite_eq_right hp]

end BitTurn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
