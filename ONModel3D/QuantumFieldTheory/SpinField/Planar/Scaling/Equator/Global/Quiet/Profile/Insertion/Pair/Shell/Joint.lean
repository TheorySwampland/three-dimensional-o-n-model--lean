module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the magnetic terms, enlarging the holes, and changing
normalization all leave a positive power after multiplication by the
four powers from the volume and the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {r η D U V K N M E G A J m n : ℝ}

theorem joinCost_bound (hr : r ∈ Ioc (0:ℝ) 1) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (he : RadiusBound r U (-(3/4+η)) E) (hg : RadiusBound r V (-(3/4+η)) G)
    (ha : RadiusBound r K (-(3+η)) A) (hj : RadiusBound r N (9/4) J)
    (hm : RadiusBound r M 0 m) (hn : RadiusBound r M 0 n) :
    RadiusBound r (joinCost D U V K N M M) (-(15/4+2*η)) (joinCost D E G A J m n) := by
  have h₀ : 0 ≤ D+1 := by positivity
  have h₁ := (he.left h₀).mul ((hg.weaken hr (by linarith : -(3+η) ≤ -(3/4+η))).add ha) hr.1
  have h₂ := (ha.left h₀).mul hg hr.1
  have h₃ := (ha.mul ha hr.1).mul hj hr.1
  have h₄ := hm.mul hn hr.1
  exact (((h₁.weaken hr (by linarith : -(15/4+2*η) ≤ _)).add (h₂.weaken hr
    (by linarith))).add (h₃.weaken hr (by linarith))).add (h₄.weaken hr (by linarith))

theorem joinCost_homogeneous (D U V K N M a : ℝ) :
    joinCost D (U*a) (V*a) (K*a) N (M*a) (M*a) = joinCost D U V K N M M * a^2 := by
  unfold joinCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
