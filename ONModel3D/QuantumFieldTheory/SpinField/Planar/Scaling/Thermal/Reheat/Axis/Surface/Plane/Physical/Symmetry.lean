module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Symmetry.Surface

/-! Magnetic symmetries that preserve the spatial translates of the
magnetic image preserve the spacetime net and all its translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame

open Equator.Loop.Time
open Light.Plane (rectangle)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Equator.Rigid.Special.Axis.MagneticNet
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Set

variable {Ω : H} {N : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {C : ℂ → H →L[ℂ] H} (P : Frame Ω N T C) (hA : Light.Symmetry.Ambient Ω N)

open Light.Symmetry (stabilizer mem_stabilizer Magnetic Frames)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Table (translation)
open Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {J : F →ₗᵢ[ℂ] H}

include P hA

theorem parallel {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D)
    (hspace : ∀ y x, x ∈ Set.range J → T.op (UniqueCFT.Geometry.Pulse.plane y) x ∈ Set.range J)
    (u : stabilizer N J) (y : ℂ) (x : H) :
    u.val (T.op (UniqueCFT.Geometry.Pulse.plane y) x) = T.op (UniqueCFT.Geometry.Pulse.plane y) (u.val x) := by
  let A := fun w : ℂ => translation T (UniqueCFT.Geometry.Pulse.plane w)
  refine m.parallel hA A ?_ ?_ hspace ?_ u y x
  · intro v
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hlim : Tendsto (fun w' => -UniqueCFT.Geometry.Pulse.plane w + UniqueCFT.Geometry.Pulse.plane w') (𝓝 w) (𝓝 0) := by
      simpa only [neg_add_cancel] using (UniqueCFT.Geometry.Pulse.continuous_plane.tendsto w).const_add (-UniqueCFT.Geometry.Pulse.plane w)
    have h₁ := ((T.op (UniqueCFT.Geometry.Pulse.plane w)).continuous.tendsto v).comp (T.tendsto_op hlim v)
    change Tendsto (fun y => T.op (UniqueCFT.Geometry.Pulse.plane y) v) (𝓝 w)
      (𝓝 (T.op (UniqueCFT.Geometry.Pulse.plane w) v))
    simpa only [Function.comp_def,← mul_apply_eq_comp,← T.add,add_neg_cancel_left] using h₁
  · apply LinearIsometryEquiv.ext
    intro v
    change T.op 0 v = v
    rw [T.zero]
    rfl
  · intro w C hC
    let E := (· + (-w)) ⁻¹' C
    have hE : IsOpen E := hC.preimage (continuous_id.add continuous_const)
    have heq : (· + w) ⁻¹' E = C := by
      ext z
      simp only [E,Set.mem_preimage,add_assoc,add_neg_cancel,add_zero]
    refine ⟨E,hE,?_⟩
    have h := P.spatial w E hE
    rw [heq] at h
    exact h

theorem stabilizes (hs : Null.Spectrum T) {D : VonNeumannAlgebra H}
    (m : Magnetic Ω N J D)
    (hspace : ∀ y x, x ∈ Set.range J → T.op (UniqueCFT.Geometry.Pulse.plane y) x ∈ Set.range J)
    (u : stabilizer N J) :
    (∀ p x, u.val (T.op p x) = T.op p (u.val x)) ∧
    ∀ O, IsOpen O → conjugate u.val (P.model.net.alg O) = P.model.net.alg O :=
  Null.surface_spatial_symmetry P.speed P.generated P.vacuum P.cyclic P.covariant hs
    (fun _ => P.section_eq) (m.fixed u.property) (mem_stabilizer.mp u.property).2
    (P.parallel hA m hspace u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
end
