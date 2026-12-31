module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The even and polar gains are strictly above one and two
respectively. Deduct the two scalar losses and leave the same
positive remainder in both shell estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {r d η D L C A J U W a p M N V K : ℝ}

theorem RadiusBound.transfer (hr : 0 < r) (hd : 0 < d) (p : ℝ) :
    RadiusBound r ((8192/d)^p) p ((8192*r/d)^p) := by
  rw [show 8192*r/d = 8192/d*r by ring]
  exact RadiusBound.scale hr (by positivity) p

theorem even_shell (hr : r ∈ Ioc (0:ℝ) 1) (hd : 0 < d)
    (hη : η ∈ Ioc (0:ℝ) (1/16)) (hp : 1+3*η ≤ p)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : RadiusBound r (J*a^2) (-(15/4+2*η)) U)
    (hA : RadiusBound r (K*a) (-(3+η)) A) (hW : RadiusBound r N (9/4) W) :
    U + (D*A^2*W + L*(C*(8192*r/d)^p*A^2)) ≤
      (J + (D*K^2*N + L*(C*(8192/d)^p*K^2))) * a^2 * r^(-5+η) := by
  have h₁ := ((hA.square hr.1).left hD).mul hW hr.1
  have h₂ := (((RadiusBound.transfer hr.1 hd p).left hC).mul (hA.square hr.1) hr.1).left hL
  have h₃ := (hU.weaken hr (by linarith only [hη.2] : -5+η ≤ -(15/4+2*η))).add
    ((h₁.weaken hr (by linarith only [hη.2])).add (h₂.weaken hr (by linarith only [hp])))
  exact h₃.le.trans_eq (by ring)

theorem polar_shell (hr : r ∈ Ioc (0:ℝ) 1) (hd : 0 < d)
    (hη : η ∈ Ioc (0:ℝ) (1/16)) (hp : 2+3*η ≤ p)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hU : RadiusBound r (J*a^2) (-(15/4+2*η)) U)
    (hA : RadiusBound r (K*a) (-(3+η)) A) :
    D*r^4*U + L*(C*(8192*r/d)^p*(V*(r^4*A^2))) ≤
      (D*J + L*(C*(8192/d)^p*(V*K^2))) * a^2 * r^η := by
  have h₀ : RadiusBound r 1 4 (r^4) := by
    simpa only [rpow_ofNat] using RadiusBound.power hr.1 4
  have h₁ := (h₀.left hD).mul hU hr.1
  have h₂ := (((RadiusBound.transfer hr.1 hd p).left hC).mul
    ((h₀.mul (hA.square hr.1) hr.1).left hV) hr.1).left hL
  have h₃ := (h₁.weaken hr (by linarith only [hη.2] : η ≤ 4 + -(15/4+2*η))).add
    (h₂.weaken hr (by linarith only [hp]))
  exact h₃.le.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
