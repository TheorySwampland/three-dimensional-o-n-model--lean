module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic

/-! # The finite magnetic extension of the critical white experiment

Each active magnetic letter has its own fair pair of signs in the
reference law. Tilting by its conditional likelihood retains the
Gaussian coordinates and all true spins in the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

def channel (j : Tag) (p : Sample) : ℝ :=
  Relay.trial j.2.1 j.2.2 p.1.1 (p.2 j)

def factor (A : Finset Tag) (p : Sample) : ℝ := ∏ j ∈ A, channel j p

def law (ν : Channel.State) (X : ℝ) (A : Finset Tag) : Measure Sample :=
  ((White.law ν X).prod bits).withDensity fun p => ENNReal.ofReal (factor A p)

def weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) : ℝ :=
  White.weight ν X U D p.1 * factor A p

def fill (B : Finset Site) (p : Sample × Pattern 2 B) : Sample :=
  (White.fill B (p.1.1, p.2), p.1.2)

/-- Joint density on the true spins J, white entries D, and magnetic
entries A, after integrating out the other spins in U. -/
def density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) : ℝ :=
  ∫ η, weight ν X U D A (fill (U \ J) (p, η)) ∂reference 2 (U \ J)

def charge (ν : Channel.State) (X : ℝ) : Entry → ℝ
  | .inl i => White.charge ν X i
  | .inr j => ∫ p, Real.log (channel j p) ∂law ν X {j}

def H (ν : Channel.State) (X : ℝ) (F : Finset Entry) : ℝ :=
  (∑ i ∈ F, charge ν X i) - cost same base (law ν X F.toRight) F

def support : Entry → Finset Site
  | .inl (.inl i) => {i}
  | .inl (.inr j) => {j.1}
  | .inr j => j.2.1

def restrict (U : Finset Site) (F : Finset Entry) : Finset Entry :=
  F.filter fun i => support i ⊆ U

def localH (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) : ℝ :=
  H ν X (restrict U F)

theorem localH_eq (ν : Channel.State) (X : ℝ) {U : Finset Site} {F : Finset Entry}
    (hs : ∀ i ∈ F, support i ⊆ U) : localH ν X U F = H ν X F := by
  rw [localH,restrict,filter_true_of_mem hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
