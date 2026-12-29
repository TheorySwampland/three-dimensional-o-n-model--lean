module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Finish

/-! Fixed-aperture readings. All terms are taken before averaging in
time, including the signed time driver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open Solo (signal q error)

def retained (S : Finset Sweep.Site → ℝ) (p : ℝ) : ℝ → ℝ :=
  signal S (q p 1)

def motion (S : Finset Sweep.Site → ℝ) (p x t : ℝ) :=
  mix p (fun b => work S b t) x

def action (S : Finset Sweep.Site → ℝ) (p x t : ℝ) :=
  retained S p t + motion S p x t + angleRate S p (t,x)

def reserve (S : Finset Sweep.Site → ℝ) (x t : ℝ) :=
  pairLog S t + error S (exp x) t

def budget (S : Finset Sweep.Site → ℝ) (p x t : ℝ) :=
  1 + action S p x t + reserve S x t + |driver S p x t|

def Cost (S : Finset Sweep.Site → ℝ) (p x : ℝ) : Prop :=
  WindowCost (fun t => profile S p (t,x)) (budget S p x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
