module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment

/-! A finite perturbation of the updated law agrees in moment with the single formal update by the summed potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

def Tilt (d k I : ℕ) (C : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p q : Y → Law X) (z : Law Y)
    (H V f : X → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (∀ x, |V x| ≤ ε) →
    (∀ x, |f x| ≤ 1) → z.mean (fun y => (q y).mean (fun x => |H x|^I)) ≤ ε^I →
    (∀ i ≤ d, ∀ g : X → ℝ, g = f ∨ g = 1 →
      Moment z I (ε^d) (fun y => (p y).mean (V^i*g) - read d (response (q y) H (V^i*g)))) →
    Moment z k (C*ε^d) (fun y => read d (response (p y) V f) -
      read d (response (q y) (H+V) f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
