module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Annulus
public import UniqueCFT.Conformal.Pressure.NotchTube
public import UniqueCFT.Conformal.Pressure.Notch
public import UniqueCFT.Conformal.Pressure.Turn
public import UniqueCFT.Conformal.Pressure.Budget.Swap

/-! Use the vacuum-preserving rail motion for both directions of a physical lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Table (translate_eq)
open PulseWord.Algebra

/-- The Weyl motion fixes the vacuum even when the chosen strong
translation on the ambient net is only known to implement covariance. -/
theorem switch_motion (D : CutData K.system) (V : RailMotion G.net G.vacuum 1) (a : ℝ) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    ∀ U, IsOpen U → conjugate u (G.net.alg U) =
      conjugate (UniqueCFT.Modular.Table.translation D.translation (a,0,a)) (G.net.alg U) := by
  refine ⟨K.weyl.vertical a * Pressure.turn K V (-a),?_,?_⟩
  · simp only [LinearIsometryEquiv.coe_mul,Function.comp_apply,Pressure.turn_fixes,
      K.vacuum_vertical]
  intro U ho
  have hi : IsOpen ((fun p : Point => p + (a,0,0)) '' U) :=
    (Homeomorph.addRight (a,0,0)).isOpenMap _ ho
  rw [conjugate_mul,Pressure.turn_on_open D V _ ho,Pressure.railShift,neg_neg,
    translate_eq (N := G.net) D.covariant,translate_eq (N := G.net) D.covariant,
    K.vertical_image _ _ hi,image_image]
  apply congrArg G.net.alg
  have he (p : Point) : nullMove 0 0 a (p+(a,0,0)) = p+(a,0,a) := by
    obtain ⟨q,x,u⟩ := p
    simp [nullMove]
  simp only [he]

theorem platform (D : CutData K.system) (V : RailMotion G.net G.vacuum 1)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net)) (hc : CircleCover (planeNet G.net) 1)
    (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (ho : Notch.Outer (planeNet G.net)) (hi : IsolatedCost G.vacuum (planeNet G.net)) :
    Capped.PlatformData D G.vacuum where
  vacuum := rfl
  unit := hΩ
  cyclic := G.cyclic
  planar := hm
  circle := ⟨1,hc⟩
  rigid := hr
  horizontal := hh
  boosts := boosts K
  propagate := hp
  cost := hi
  reflected := Pressure.MixedCut.reflected_cost (Pressure.MixedCut.of_cutData D hΩ) K hΩ
  outer := ho
  reflection := ⟨Pressure.Budget.reflection K⟩
  translate := switch_motion D V

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
