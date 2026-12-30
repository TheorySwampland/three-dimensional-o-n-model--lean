module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
import UniqueCFT.Geometry.Pulse.Frame

/-! Covariance of the lifted boosts and mirror on open regions.
For each exterior patch it suffices to move invariant operators. -/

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

open QFTInfra.Foundation.Minkowski
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (reflect_twice continuous_reflect)

include hA in
theorem physical_open (hs : Null.Spectrum T) {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    (hfixed : ∀ r > 0, ∀ p L (hL : IsProperOrthochronous L) (Y : H →L[ℂ] H),
      let B := boostAt P.model.vacuum (P.model.net.cut 0) r
      (Y ∈ P.model.net.alg (wedge p L hL) ∧ ∀ u : D, u.val.conjStarAlgEquiv Y = Y) ↔
      (B.conjStarAlgEquiv Y ∈ P.model.net.alg (boost r '' wedge p L hL) ∧
        ∀ u : D, u.val.conjStarAlgEquiv (B.conjStarAlgEquiv Y) = B.conjStarAlgEquiv Y))
    (hreflect : ∀ p L (hL : IsProperOrthochronous L), ∀ Y ∈ P.model.net.alg (wedge p L hL),
      (∀ u : D, u.val.conjStarAlgEquiv Y = Y) →
        (mirror P.model.base).push Y ∈ P.model.net.alg (reflect ⁻¹' wedge p L hL)) :
    (∀ r > 0, ∀ O, IsOpen O →
      conjugate (boostAt P.model.vacuum (P.model.net.cut 0) r) (P.model.net.alg O) =
        P.model.net.alg (boost r '' O)) ∧
    ∀ O, IsOpen O → (mirror P.model.base).image (P.model.net.alg O) = P.model.net.alg (reflect ⁻¹' O) := by
  have hc : Notch.Compatible N P.model.net := P.compatible
  have hT : T.Covariant P.model.net.alg := P.covariant
  have hmove := Null.translate (G := P.model) hT P.vacuum hs
  let B := boostAt P.model.vacuum (P.model.net.cut 0)
  have hb (r : ℝ) (hr : 0 < r) (O : Set Point) (ho : IsOpen O) :
      conjugate (B r) (P.model.net.alg O) ≤ P.model.net.alg (boost r '' O) := by
    refine Boost.image_le_of_basis P.model.net T hT (B r) hr (hmove.1 r hr) ?_ O ho
    intro d R hd' hR
    refine P.localize_disk hA hd hcompact hΩ hm hd' hR
      (boost_start hc hT hr d (hmove.1 r hr)) ?_
    intro x hx
    exact fixed_patch P.model D hr (B r) (hfixed r hr) hd' hx
  let C := mirror P.model.base
  have hj (O : Set Point) (ho : IsOpen O) :
      C.image (P.model.net.alg O) ≤ P.model.net.alg (reflect ⁻¹' O) := by
    refine Mirror.image_le_of_basis P.model T hT hmove.2 ?_ O ho
    intro d R hd' hR
    refine P.localize_disk hA hd hcompact hΩ hm hd' hR
      (mirror_start hc hT d hmove.2) ?_
    intro x hx
    exact Mirror.fixed_patch P.model D hreflect hd' hx
  constructor
  · intro r hr O ho
    have hbi : B r⁻¹ = (B r)⁻¹ := by
      dsimp only [B]
      rw [boostAt_eq P.model.base,boostAt_eq P.model.base,Real.log_inv,unitary_neg]
    have he := hb _ (inv_pos.mpr hr) _ (Equator.Rigid.Special.Axis.Turn.isOpen_boost_image hr ho)
    rw [hbi,conjugate_le,inv_inv,Set.image_image] at he
    simp only [boost_inv hr,Set.image_id'] at he
    exact le_antisymm (hb r hr O ho) he
  · intro O ho
    have he := C.image_mono (hj _ (ho.preimage continuous_reflect))
    rw [Set.preimage_preimage,show (fun x => reflect (reflect x)) = id from funext reflect_twice,
      Set.preimage_id,C.image_twice] at he
    exact le_antisymm (hj O ho) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
end
