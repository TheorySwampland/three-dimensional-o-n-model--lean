module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Steps
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition

/-! Two folded tests on each face and the negative-source cost on a finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask

open Finset Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField
open NonGaussian (twoPoint betaChi)
open NonGaussian.Bridge (freeResponse)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint (layer mirror)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Moment (X)

variable {R : ℕ} {e : Side} {x y : Site}

abbrev ν := XY.freeState betaChi

abbrev G (x : Site) := twoPoint ν x

abbrev pair (S : Finset Site) := freeResponse NonGaussian.Threshold.betaChi_pos.le S

def density (R : ℕ) := X R / (R:ℝ)^3

def amplitude (R : ℕ) := X R / (R:ℝ)^(3/2:ℝ)

def edge (R : ℕ) (e : Side) (x y : Site) :=
  (G x - G (mirror R e x)) * G (mirror R e y - y) * G (sink R - y)

def cost (R : ℕ) (S : Finset Site) :=
  ∑ e : Side, (G (sink R) * G (mirror R e 0) +
    ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, edge R e x y)

def weight (R : ℕ) (p : Site → ℝ) (x : Site) :=
  p x * ∑ y ∈ box (2*R), p y * G (y-x)

def retained (R : ℕ) (p : Site → ℝ) (S : Finset Site) :=
  ∑ x ∈ box (2*R) ∩ S, weight R p x

def Envelope : Prop :=
  ∃ C:ℝ, 0<C ∧ ∀ᶠ R:ℕ in atTop, G (sink R) ≤
    C * (density R * amplitude R * (1 + Real.log R) + density R ^ 2 * X R)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask
end
