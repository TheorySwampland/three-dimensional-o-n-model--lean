module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Sizing
import Mathlib.Tactic.Linarith

/-! Realize the geometric part of the registration ledger. Only
the local sum over alternative placements still uses graph fees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


variable {J : Type} {hb : 0 < b}


namespace Labels

def sizing (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)
    {B C D R : ℝ} (hc : Capacity n b A B C D R)
    (d : Finset (Cell (n*b)) → ℕ) (fee : J → ℝ) (α : ℝ)
    (hu : ∀ t ∈ source n b A ha, ∑ j ∈ fiber q.domain q.label t,
      fee j * Real.exp ((α+2)*((q.site j).card:ℝ)) ≤
        Real.exp ((∑ i ∈ t, Fusion.degree d i : ℕ):ℝ)) :
    (q.registration hn hb' hA).Sizing
      (G := blocks (contact (n*b) A ha)) (S := active (n*b) A ha)
      id d B D where
  parent := Cell.parent hb
  near := zone A
  far := zone A
  l j := (q.site j).card
  fee := fee
  C := C
  R := R
  α := α
  positive := hc.positive
  lower := hc.lower
  upper := hc.upper
  children := children hb hc.child
  contact := adjacent hn hA hb
  nearby x := (mul_le_mul_of_nonneg_left (show D ≤ 2*D by linarith [hc.lower])
    (Nat.cast_nonneg _)).trans (hc.bound x)
  inside j hj := (q.move j hj).inside
  allocate := hu
  cover _ _ := mem_zone
  capacity := hc.bound
  size _ _ := le_rfl

end Labels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
