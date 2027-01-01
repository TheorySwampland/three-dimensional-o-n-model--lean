module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Sine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror

/-! Extend a family of positive-side sensors equivariantly. This
version works for calibrated readings of different frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
variable {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}

structure Side (s : Resolution) (I : Type) where
  B : ℝ
  nonneg : 0 ≤ B
  read : ∀ m, Fin (s.count m) → I → Field 2 → ℝ
  continuous : ∀ m i a, Continuous (read m i a)
  reflected : ∀ m i a, Continuous (read m i a ∘ mirrorField)
  bound : ∀ m i a ω, |read m i a ω| ≤ B
  localize : ∀ m i a, Measurable[info (s.cap m i)] (read m i a)

namespace Side

variable (d : Side s I)

def symm (m : ℕ) (i : Fin (s.count m)) (a : I) : Field 2 → ℝ :=
  if i ∈ s.side m then d.read m i a else d.read m (s.pair m i) a ∘ mirrorField

omit [Fintype I] in
theorem moves (m : ℕ) (i : Fin (s.count m)) (a : I) (ω : Field 2) :
    d.symm m i a (mirrorField ω) = d.symm m (s.pair m i) a ω := by
  by_cases h : i ∈ s.side m <;> simp [symm,s.transport,s.square m i,h,mirror_twice]

def grid (m : ℕ) : Grid (s.count m) I where
  read := d.symm m
  continuous i a := by
    unfold symm
    split
    · exact d.continuous _ _ _
    exact d.reflected ..
  B := d.B
  bound i a ω := by
    unfold symm
    split
    · exact d.bound ..
    exact d.bound m _ a (mirrorField ω)

def instrument : Instrument s I where
  B := d.B
  nonneg := d.nonneg
  grid := d.grid
  uniform _ := rfl
  moves := d.moves
  localize m i a := by
    change Measurable[info _] (d.symm m i a)
    unfold symm
    split
    · exact d.localize ..
    refine (d.localize m (s.pair m i) a).comp (Letter.Packet.Field.Plane.mirror_info ?_)
    intro x hx
    simpa only [s.square m i] using cap_mirror s m (s.pair m i) hx

end Side

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
