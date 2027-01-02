module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All the allowance inequalities are uniform in the real marker
position and in the signed direction. Only their starting depth
depends on the requested precision and moment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Finset Real TreeJet WordJet PowerSeries
open Exchange.Cost (Rate)
open scoped Classical Topology

variable {k j P : ℕ} {σ χ ε D : ℝ}

structure Terms (p : Rate k) (j P : ℕ) (Z G σ B D ε χ : ℝ) : Prop where
  budget : Budget p j B D ε χ
  moment : Moment p j P
  cost : Exchange.Station.cost Z (p.τ j) (p.M j) ≤ p.E j/4
  precision : (((k:ℝ)+1)*p.τ j)*(p.M j*p.M j) ≤ p.E j/4
  allowance : exp (2*p.high*j)*G ≤ p.B j
  cover : exp (-σ*j)*G^2 ≤ p.E j

theorem terms (p : Rate k) (Z G B : ℝ)
    (hχ : 0 < χ) (hp : 2*(D+2) ≤ p.power) (hl : p.low ≤ ε/(2*((k:ℝ)+1)))
    (hs : 2*p.decay ≤ σ) (hm : 8*((P:ℝ)+1)*p.low ≤ p.decay) :
    ∀ᶠ j : ℕ in atTop, Terms p j P Z G σ B D ε χ := by
  filter_upwards [budget p B hχ hp hl,moment p P hm,p.precision (Z*Z),
    p.precision ((k:ℝ)+1),p.scaled G,Adjust.save
      (show p.decay < σ by linarith only [p.decay_pos,hs]) (G^2)]
    with j ha hb hc hd he hf
  exact ⟨ha,hb,hc,hd,he,(mul_comm ..).trans_le hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
