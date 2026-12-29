module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Motion

/-! The actual derivative corrected by a local invariant scalar
is a signed tangent at every stage. In particular the contraction
theorem applies to its Gibbs projection through the true wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine one child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable shift_dependsOn)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L m n : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}
open Gain (stages Tangent)

theorem adjusted_tangent (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (hy : 4*(width m:ℝ)^n ≤ (width L:ℝ))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (c : Spacing) (b : Law A) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (z t : ℝ)
    (B : ℕ → Observable) (hb : Scalar (radius m L n) (B n)) :
    let P := source ν hS p c hψ b e freq hl
    let K := Mask.update ψ f R e freq g m z t
    let V := start ν S p c ψ b e freq L
    Tangent (radius m L n) (adjusted P K V B n) := by
  intro P K V
  let x := Real.log (width L)
  let A₀ (s : ℝ) (σ : Ω) := (Tree.push K)^[n] (Flow.entrance ν S p c ψ b e freq s σ) 0
  have hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a :=
    Flow.entrance_continuous hS x
  have hv : ∀ i a, Continuous fun σ => V σ i a := start_continuous hS ht
  have hshape := start_support (ν := ν) (p := p) (c := c) (b := b)
    (e := e) (freq := freq) hS hψ hl hy K
  have hcolor (s : ℝ) (q : Tag.Color) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
      (hq : q.Acts U) (σ : Ω) :
      q.Carries (Tag.marginal (A₀ s σ)) (Tag.marginal (A₀ s (rotateConfig U σ))) :=
    Flow.push_color (P := Flow.entrance ν S p c ψ b e freq s)
      (Flow.entrance_color hS s) ψ f R e freq g m z t n q U hq σ 0
  have hder (σ : Ω) (a : A × Tag.Bits) :
      HasDerivAt (fun s => (A₀ s σ).mass a) (velocity P K V n σ 0 a) x :=
    Flow.drive_deriv K (fun j y => (Flow.regular hS ht σ j y).2.2) n 0 a
  have hu : Tangent (radius m L n) (fun σ => velocity P K V n σ 0) :=
    ⟨velocity_continuous P K V hp hv n 0,fun a => (hshape a).2,
      Gain.Private.derivative_zero A₀ hder,Gain.Private.derivative_color A₀ hder hcolor⟩
  refine Gain.Private.corrected_tangent hu (Gain.stages_continuous P m K hp n 0)
    (fun a => (hshape a).1) ?_ hb.continuous hb.support hb.invariant
  intro q U hq σ
  simp only [stages_read]
  exact hcolor x q U hq σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
