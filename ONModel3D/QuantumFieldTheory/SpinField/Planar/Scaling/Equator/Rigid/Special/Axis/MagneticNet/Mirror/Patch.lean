module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Separate
import UniqueCFT.Geometry.Pulse.Frame

/-! Reflection of fixed observables in the supporting wedge gives an
exterior commutant patch for the physical modular conjugation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror

open Set Metric
open QFTInfra.Foundation.Minkowski
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (develop exists_small_develop isOpen_develop
  continuous_reflect reflect_spacelike)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fixed_patch (G : Ground H) (D : Subgroup (Motion H))
    (hfixed : ∀ p L (hL : IsProperOrthochronous L), ∀ Y ∈ G.net.alg (wedge p L hL),
      (∀ u : D, u.val.conjStarAlgEquiv Y = Y) →
        (mirror G.base).push Y ∈ G.net.alg (reflect ⁻¹' wedge p L hL))
    {d : ℝ} (hd : 0 < d) {x : ℂ} (hx : x ∈ (closedBall (0 : ℂ) d)ᶜ) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ Bornology.IsBounded V ∧
      ∀ Y ∈ G.net.alg (develop V), (∀ u : D, u.val.conjStarAlgEquiv Y = Y) →
        Y ∈ ((mirror G.base).image (G.net.alg (reflect ⁻¹' develop (ball 0 d)))).commutant := by
  obtain ⟨p,L,hL,hxW,hspace⟩ := separating_wedge hd hx
  obtain ⟨s,hs,hsub⟩ := exists_small_develop (wedge_open p L hL) hxW
  let U := reflect ⁻¹' develop (ball 0 d)
  let V := reflect ⁻¹' wedge p L hL
  have hlocal : G.net.alg V ≤ (G.net.alg U).commutant := by
    refine G.locality U V ((isOpen_develop isOpen_ball).preimage continuous_reflect)
      ((wedge_open _ _ _).preimage continuous_reflect) ?_
    intro z hz w hw
    exact (reflect_spacelike z w).mp (hspace _ hz _ hw)
  refine ⟨ball x s,isOpen_ball,mem_ball_self hs,isBounded_ball,?_⟩
  intro Y hY hy
  let C := mirror G.base
  have hpush := hlocal (hfixed p L hL Y (G.net.mono hsub hY) hy)
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hpush _ (C.mem_image.mp hX)
  simpa only [C,UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_twice] using C.push_commute he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror
