module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Geometry.Wedge.Translation
public import UniqueCFT.Geometry.Pulse.Dilation
public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Pulse.Net

/-! A dilation group of a physical vacuum. The parameter is the logarithm
of the length scale. It moves the algebra of every open spacetime region
and the translations, and it gives the scaling of the planar net. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {V : ℝ → Motion E}

/-- A strongly continuous unitary dilation of the whole net. -/
structure Dilates (G : Ground E) (T : Translation E) (V : ℝ → Motion E) : Prop where
  vacuum : ∀ r, V r G.vacuum = G.vacuum
  add : ∀ r s, V (r + s) = V r * V s
  strong : ∀ x, Continuous fun r => V r x
  image : ∀ r (O : Set Point), IsOpen O →
    conjugate (V r) (G.net.alg O) = G.net.alg ((fun p => Real.exp r • p) '' O)
  translate : ∀ r p x, V r (T.op p x) = T.op (Real.exp r • p) (V r x)

/-- Every dilation of the plane is implemented on the planar net. -/
theorem Dilates.planar (h : Dilates G T V) (s : ℝ) (hs : 0 < s) :
    PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => s • z) := by
  refine ⟨(V (Real.log s))⁻¹, ?_, ?_⟩
  · exact (congrArg (V (Real.log s)).symm (h.vacuum (Real.log s)).symm).trans
      ((V (Real.log s)).symm_apply_apply _)
  intro A ho _
  have hu := ho.preimage (show Continuous (fun z : ℂ => s • z) by fun_prop)
  have hh := h.image (Real.log s) (develop ((fun z => s • z) ⁻¹' A)) (isOpen_develop hu)
  rw [Real.exp_log hs, develop_image_preimage hs.ne'] at hh
  rw [planeNet_open _ hu, planeNet_open _ ho, ← hh, conjugate_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
