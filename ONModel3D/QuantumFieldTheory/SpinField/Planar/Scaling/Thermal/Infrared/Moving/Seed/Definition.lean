module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.State

/-! Keep the incoming signs fixed and let the incoming positions vary.
These formulas agree with the initial tests whenever the new sheet
is separated from both supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial (Good)
open Stress.Insertion.Radial.Buffer (mass)
open Dose.Neutral.Dipole (vacuum)
open Dose.Neutral.Fourier (cosine)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region)
open Angular.Double (wedge)
open scoped Topology InnerProductSpace

variable {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {n : ℕ} {a : Sheet}
    {R : Region a} {κ : Location → ℝ}

def basicAt (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) :=
  wedge (vacuum K Δ) (cosine K Δ z q)

def linearAt (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (q : Fin n → Bool)
    (z : Config 2 n) (p : Location) :=
  wedge (cosine K Δ (two p) ![true,false]) (Initial.join K Δ ![true,false] q (two p) z)

def pieceAt (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (q : Fin n → Bool)
    (z : Config 2 n) (u : Location × Location) (b : Bool) :=
  wedge (cosine K Δ (four u) (signs4 b)) (Initial.join K Δ (signs4 (!b)) q (four u) z)

def quadraticAt (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (q : Fin n → Bool)
    (z : Config 2 n) (u : Location × Location) :=
  (1/2:ℝ) • (pieceAt K Δ q z u true + pieceAt K Δ q z u false)

def startAt (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (R : Region a)
    (κ : Location → ℝ) (t : ℝ) (z : Config 2 a.n) :=
  basicAt K Δ a.q z +
    (2*t) • (∫ p in R.site, κ p • linearAt K Δ a.q z p) +
    t^2 • (∫ u in R.clear, (κ u.1 * κ u.2) • quadraticAt K Δ a.q z u)

theorem startAt_center (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (R : Region a)
    (κ : Location → ℝ) (t : ℝ) :
    startAt K Δ R κ t a.z = Initial.start K Δ R κ t := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
