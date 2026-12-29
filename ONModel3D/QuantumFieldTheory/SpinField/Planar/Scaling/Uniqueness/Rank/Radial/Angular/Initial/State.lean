module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Mixed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Signal

/-! Before any contraction the fixed word and the moving dipole
can occur in either radial order. Their alternating product is
defined directly on the joint configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label Cut charge)
open Thermal.Dose.Leg.Insert (neutral)
open Double (wedge skew)

def basic (K : Kernel 2) (Δ : ℝ) (a : Sheet) :=
  wedge (vacuum K Δ) (cosine K Δ a.z a.q)

def linear (K : Kernel 2) (Δ : ℝ) (a : Sheet) (p : Location) :=
  wedge (cosine K Δ (two p) ![true,false]) (join K Δ ![true,false] a.q (two p) a.z)

def piece (K : Kernel 2) (Δ : ℝ) (a : Sheet) (u : Location × Location) (b : Bool) :=
  wedge (cosine K Δ (four u) (signs4 b))
    (join K Δ (signs4 (!b)) a.q (four u) a.z)

def quadratic (K : Kernel 2) (Δ : ℝ) (a : Sheet) (u : Location × Location) :=
  (1/2:ℝ) • (piece K Δ a u true + piece K Δ a u false)

def first (K : Kernel 2) (Δ : ℝ) (R : Region a) (κ : Location → ℝ) :=
  ∫ p in R.site, κ p • linear K Δ a p

def second (K : Kernel 2) (Δ : ℝ) (R : Region a) (κ : Location → ℝ) :=
  ∫ u in R.clear, (κ u.1 * κ u.2) • quadratic K Δ a u

def start (K : Kernel 2) (Δ : ℝ) (R : Region a) (κ : Location → ℝ) (t : ℝ) :=
  basic K Δ a + (2*t) • first K Δ R κ + t^2 • second K Δ R κ

inductive Root (K : Kernel 2) (Δ : ℝ) : Copies K Δ → Prop
  | basic (a : Sheet) (ha : charge a.q = 0) : Root K Δ (Initial.basic K Δ a)
  | start {a : Sheet} (ha : charge a.q = 0) (R : Region a) (hne : R.site.Nonempty)
      {κ : Location → ℝ} (hκ : Continuous κ) (ht : tsupport κ ⊆ interior R.site)
      (t : ℝ) : Root K Δ (Initial.start K Δ R κ t)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
