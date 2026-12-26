module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit

/-! A single macroscopic layer is expanded to first order. Only
the empty exterior and one vertical probe in the other window are
needed. Both errors are quadratic in the macroscopic dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading probeSites)
open Replica.Free (Legs)

inductive One (W : Peak.Windows) (n : ℕ) : Legs → Legs → Prop
  | empty : One W n [] []
  | site (i : Site) (hi : i ∈ probeSites W n) (c : Bool) : One W n [(c,i)] [(!c,i)]

def Difference (W : Peak.Windows) (n : ℕ) (F H : Reading) (t E : ℝ) :=
  ∀ P N, One W n P N → |F P N - (H P N + t * apply W n H P N)| ≤ E

def Taylor (W : Peak.Windows) (n : ℕ) (F H : Reading) (t E : ℝ) :=
  |F [] [] - H [] [] - t * apply W n H [] []| ≤ E ∧
    |read W n F - (read W n H + t * read W n (apply W n H))| ≤ E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
