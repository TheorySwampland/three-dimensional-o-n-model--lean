module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Preservation of real trajectory pairings also transports the tangent pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open MeasureTheory Complex Set Spectral
open Poisson (transform)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ : Measure ℝ}

theorem pairing {X : ℝ → Lp ℂ 2 σ} {V : Lp ℂ 2 σ} {U : Lp ℂ 2 σ →L[ℂ] E}
    (hd : HasDerivAt X V 0)
    (he : ∀ t, ⟪U (X 0),U (X t)⟫_ℂ = ⟪X 0,X t⟫_ℂ) :
    HasDerivAt (fun t => U (X t)) (U V) 0 ∧
      ⟪U (X 0),U V⟫_ℂ = ⟪X 0,V⟫_ℂ := by
  have h : HasDerivAt (fun t => U (X t)) (U V) 0 :=
    (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have ht := (hasDerivAt_const (0:ℝ) (U (X 0))).inner ℂ h
  have hs := (hasDerivAt_const (0:ℝ) (X 0)).inner ℂ hd
  simp only [inner_zero_left,add_zero] at hs ht
  exact ⟨h,ht.unique (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall he))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
