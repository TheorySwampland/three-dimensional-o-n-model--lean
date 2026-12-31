module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Single
import Mathlib.Tactic.Ring

/-! The ideal sensor reads the same marker at every translated site. Retain the stricter auxiliary tolerance for transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal


open Stress NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine)
open UniqueCFT.Report (Law)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {c : Spacing}
    {A J : Type} [Fintype A] [MeasurableSpace A] [Fintype J] {q r m L : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {g : J → RealTest} {e : Tag.Gain} {ε d Δ t D V τ z ξ b₀ b₁ : ℝ}

omit [Fintype J] in
theorem ideal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ξ : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ) (L : ℕ) :
    signal ψ f g m z (reader h ψ ξ) ∘ Sphere.sample ν S L =
      Mask.vector ψ f g m z (Tag.ideal ν ψ f R h.continuous e ξ L) 0 := by
  let P := Tag.ideal ν ψ f R h.continuous e ξ L
  have he (σ i) : (reader h ψ ξ).law (Meet.Restart.shift i (Sphere.sample ν S L σ)) =
      P.read σ i := by
    unfold P
    simp only [← Meet.Restart.Tagged.original hν hS h hψ,Meet.Restart.sensor,Meet.Restart.box_factor]
    rfl
  have ha : Tag.Aligned L P.read := (Tag.ideal_calibrated ν ψ f R h.continuous e ξ L).aligned
  have hz (n : ℕ) : center 0 n 0 = 0 := by simp only [center,smul_zero,zero_add]
  funext σ a
  simp only [Function.comp_apply,signal,he,ha.marker.translated,Mask.vector,Noise.average,
    coarse,blend,Recovery.Layer.Match.place,hz]
  rfl

theorem promote (h : Tag.Ready ν (1/2) 2 g m z (t/2) L) :
    Tag.Ready ν (1/2) 2 g m z t L := by
  refine ⟨h.radius,h.ratio,fun hv => (h.accuracy hv).trans ?_⟩
  rw [show ((t/2)^2)^2 = (t^2)^2/16 by ring]
  exact div_le_self (sq_nonneg _) (by norm_num)

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
