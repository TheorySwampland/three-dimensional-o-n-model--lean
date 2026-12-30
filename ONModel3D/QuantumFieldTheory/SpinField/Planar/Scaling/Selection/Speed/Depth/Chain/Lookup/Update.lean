module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Use a common terminal lookup for all descendants of a masked tree.
Erasing the central child does not change any of its entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Stress
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Selection.Reference Selection.Meet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {I J A : Type} [Fintype A]

def update (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) :=
  Draw.step m (Tag.mark (A := A)) z (Mask.coefficient m (Tag.menu ψ f) g)
    (Stair.color J Prod.snd) D

variable (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits))

theorem independent (i : Site) (w v : Word (A × Tag.Bits) m)
    (h : ∀ x : ↥(box m), x.val ≠ 0 → w x = v x) :
    update ψ f g m z D i w = update ψ f g m z D i v := by
  unfold update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun d => Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x.val = 0
  · simp only [Mask.coefficient, Mask.weight, hx, ite_true, zero_mul]
  rw [h x hx]

def channel : Channel (width m) (A × Tag.Bits) where
  cell := (box m).erase 0
  rule w := update ψ f g m z D 0
    (Meet.Restart.Tagged.Omit.pad (Classical.choice (D 0).nonempty) w)

theorem omitted : (0 : Site) ∉ (channel ψ f g m z D).cell := Finset.notMem_erase _ _

theorem interior : Mixing.Interior (channel ψ f g m z D) := by
  intro i hi k
  have hu : |i k| ≤ (m:ℤ) :=
    abs_le.mpr ((box_mem_iff i m).mp (Finset.mem_of_mem_erase hi) k)
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem rule : Terminal.rule (interior ψ f g m z D) = update ψ f g m z D := by
  funext i w
  apply independent ψ f g m z D 0
  intro x hx
  simp only [Meet.Restart.Tagged.Omit.pad,dite_eq_right hx]
  rfl
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
