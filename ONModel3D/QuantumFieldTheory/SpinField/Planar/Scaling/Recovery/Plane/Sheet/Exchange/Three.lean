module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Interior

import Mathlib.Tactic.FinCases

/-! Reduce interior recovery to three separated products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le)
open Separation.Transfer (Square)
open Hole.Rectangle (Side hole collar coord)
open Hole.Layer (localOp localOp_on)
open Hole.Rectangle.Side
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "R" => (fun n => (Subtype.val (a n))⁻¹)

def Three (a : ℕ → Spacing) : Prop :=
  ∀ u v : ℂ, (∀ i, coord u i ≤ coord v i) → ∀ δ M w : ℝ, 0 < δ → 0 < w →
    let Y := hole (fun n => (a n).val⁻¹) u v δ M w
    let Z := collar (fun n => (a n).val⁻¹) u v δ M w
    Test hν hu (nested_le U hW) ht Y Z top {bottom,left,right} ∧
    Test hν hu (nested_le U hW) ht Y Z bottom {left,right} ∧
    Test hν hu (nested_le U hW) ht Y Z left {right}

include hS ha hl he in
theorem separated (h : Three hν hu hW ht a) :
    Separated hν hu (nested_le U hW) ht r := by
  intro u v hre him d hd x _ _ A hA
  have ho (i : Fin 2) : coord u i ≤ coord v i := by
    fin_cases i
    · exact hre
    · exact him
  refine .of_forall fun M => ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hp : 0 < w := hw
  exact ⟨piece (M := M) r hν hS ha hl hu hW ht he A x hA ho hd hp, h u v ho d M w hd hp⟩


include he in
theorem three_of_exterior
    (h : Lower.Surface.ExteriorTest hν (nested_le U hW) (ht.mono_left hu)) :
    Three hν hu hW ht a := by
  intro u v ho d M w hd hw
  have hr (i : ℕ) : R i = Real.exp (t i) := (congrArg Inv.inv (he i)).trans (inv_inv _)
  exact ⟨test hν hu (nested_le U hW) ht hr ho hd hw (by decide) h,
    test hν hu (nested_le U hW) ht hr ho hd hw (by decide) h,
    test hν hu (nested_le U hW) ht hr ho hd hw (by decide) h⟩


include hS ha hl hn he in
theorem expands_of_three (h : ∀ (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop),
    ∃ (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
      Three hν hu hW ht a) :
    Contact.Interior.Expands r := by
  apply Sheet.expands r hν hS ha hl hn ht he
  intro U hu
  obtain ⟨W,hW,hs⟩ := h U hu
  exact ⟨_,nested_le U hW,separated r hν hS ha hl hu hW ht he hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
