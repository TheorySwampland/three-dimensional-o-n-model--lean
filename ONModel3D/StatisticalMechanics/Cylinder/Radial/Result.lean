module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Uniform
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Result

/-! At a fixed ordered point, use the same real field and the same
aspect ratio in the path estimate and the posterior sign estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

variable {N : ℕ+} {β : ℝ}

theorem Resistance.ordered (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Resistance.Estimate N β r Resistance.wide :=
  Resistance.full hN hβ (Resistance.anchored hN hβ hm r) (Depletion.wide N hN hβ hm r)

theorem Radial.control_wide (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Radial.ControlOn N β r Resistance.wide :=
  Radial.control_of_window hN hβ (Resistance.ordered hN hβ hm r)
    (Tail.radial_wide hN hβ hm r)

theorem Radial.control (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Radial.Control N β r :=
  (Radial.control_wide hN hβ hm r).narrow

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
