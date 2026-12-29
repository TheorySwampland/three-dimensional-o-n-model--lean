module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Travel

/-! Conjugate fixed-depth quantum readings by an exact lattice translation
without changing the matrix bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit place block)
open Scaling.Equator.Plane.Bridge (Row Config place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom)
open Sheet.Mirror.MatrixAction (action action_limit)
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace

attribute [local irreducible] action

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s t u : Finset Bit}

theorem fixed_transport (d : Sweep.Site) {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole ν →L[ℂ] Whole ν} (h : Edge.Fixed hν B K T) :
    Edge.Fixed hν (B.map (Equiv.addLeft d).toEmbedding) K
      (transport hν d * T * transport hν (-d)) := by
  obtain ⟨n,M,hm,rfl⟩ := h
  rw [digit_slide]
  exact shifted_block hν d M hm

theorem transport_fixed_apply (d : Sweep.Site) (T : Whole ν →L[ℂ] Whole ν)
    (x : Whole ν) :
    (transport hν d * T * transport hν (-d)) (transport hν d x) =
      transport hν d (T x) := by
  have h : transport hν (-d) * transport hν d = 1 := by
    simpa only [neg_neg] using transport_neg hν (-d)
  change ((transport hν d * T * transport hν (-d)) * transport hν d) x = _
  rw [mul_assoc, h, mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
