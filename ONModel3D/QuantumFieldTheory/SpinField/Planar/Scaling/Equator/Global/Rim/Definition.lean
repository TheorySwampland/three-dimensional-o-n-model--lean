module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight

/-! A fixed straight test inside expanding squares. Each side wall is
described in coordinates pointing from that wall towards the fixed wall.
The bottom step has its own origin at the old bottom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

def G (S : Finset Sweep.Site → ℝ) (r w h : ℝ) : ℝ := Flat.one S r r w h

def wall (W t H : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < W ∧ -H < z.im ∧ z.im < t*z.re}

def far (r q : ℝ) : Set ℂ :=
  {z | -4*r < z.re ∧ z.re < 0 ∧ -2*r < z.im ∧ z.im < 2*r ∧
    (q^2*r ≤ |z.re| ∨ q^2*r ≤ |z.im|)}

def bed (r t H : ℝ) : Set ℂ :=
  {z | |z.re| < 4*r ∧ 0 < z.im ∧ z.im < H + t*z.re}

def deep (r : ℝ) : Set ℂ :=
  {z | |z.re| < 4*r ∧ -5*r < z.im ∧ z.im < 0}

def panel (W H x : ℝ) : Set ℂ :=
  wall W (-(1/128)) H ∪ (wall W (1/128) H ∩ {z | x ≤ z.re})

def flank (S : Finset Sweep.Site → ℝ) (r q W t H : ℝ) : ℝ :=
  mutualCost S (wall W t H) (far r q)

def base (S : Finset Sweep.Site → ℝ) (r t H : ℝ) : ℝ :=
  mutualCost S (bed r t H) (deep r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
