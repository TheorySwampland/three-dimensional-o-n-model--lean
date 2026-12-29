module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Telescope

/-! Geometry and cost of a wall after moving the old corner to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

def extra (r d t H : ℝ) : Set ℂ :=
  {z | -(4*r - (1-d)*r) < z.re ∧ z.re ≤ 0 ∧ -H < z.im ∧ z.im < t*z.re}

def Side (S : Finset Sweep.Site → ℝ) (M : ℝ) : Prop :=
  ∀ {r d q t H W : ℝ}, 0 < r → d ∈ Ioc (0:ℝ) (1/2) → 0 < q →
    16*q/d ≤ d/256 → |t| ≤ d/256 → H ∈ Icc (r/3) r → W ∈ Icc r (5*r) →
    ∀ {E : Set ℂ}, Sweep.Window E →
      (∀ z ∈ E, d*r/2 ≤ z.re ∧ z.re < W ∧ -H < z.im ∧ |z.im - t*z.re| ≤ 2*q*r) →
      ((∀ z ∈ E, t*z.re ≤ z.im) ∨ (∀ z ∈ E, z.im < t*z.re)) →
      debit S E (wall W t H) (extra r d t H) ≤
        (flank S r q W (t+16*q/d) H - flank S r q W (t-16*q/d) H) +
          min (G S (d/8*r) (d/8*r/8) (2*q^2*r)) (32 * |M| * q^4*r^2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
