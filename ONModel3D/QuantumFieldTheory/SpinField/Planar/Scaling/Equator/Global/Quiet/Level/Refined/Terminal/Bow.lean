module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Definition

/-! The bridge and leaf estimates use the same angular scale as the dyadic readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Real
open Bow (Bounds Readout Requires mark pitch link)

structure End (F : Readout) (h : ℝ) (k i : ℕ) (A : ℝ) : Prop where
  outer : Bounds A fun z =>
    let d := pitch h k z.1
    F z (Bow.upper z d (mark k i) (mark k (i+1))) - F z (Bow.join z d (mark k i) (mark k (i+1)))
  inner : Bounds A fun z =>
    let d := pitch h k z.1
    F z (Bow.lower z d (mark k i) (mark k (i+1))) -
      F z (Bow.cap z d (mark k i) ∩ Bow.cap z d (mark k (i+1)))

def LinkListed (t : ℝ × ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  Bow.Listed t (fun z => Bow.join z (Bow.span z.1 h (j+1)) π 0) ∧
    Bow.Listed t (fun z => Bow.arm z (Bow.span z.1 h (j+1)) π ∪ Bow.arm z (Bow.span z.1 h (j+1)) 0) ∧
    Bow.Listed t (fun z => Bow.cap z 0 0 ∩ Bow.join z (Bow.span z.1 h (j+1)) π 0) ∧
    Bow.Listed t (fun z => Bow.cap z 0 0)

def EndListed (t : ℝ × ℝ → ℝ) (h : ℝ) (k i : ℕ) :=
  Bow.Listed t (fun z => Bow.upper z (pitch h k z.1) (mark k i) (mark k (i+1))) ∧
    Bow.Listed t (fun z => Bow.lower z (pitch h k z.1) (mark k i) (mark k (i+1))) ∧
    Bow.Listed t (fun z => Bow.join z (pitch h k z.1) (mark k i) (mark k (i+1))) ∧
    Bow.Listed t (fun z => Bow.cap z (pitch h k z.1) (mark k i) ∩
      Bow.cap z (pitch h k z.1) (mark k (i+1)))

def Links (F : Readout) (t : ℝ × ℝ → ℝ) : Prop :=
  ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ h ∈ Ioc (0:ℝ) ε, ∀ j : ℕ,
      LinkListed t h j →
      Bounds (D*(h/2^j)^(1+σ)) (link F h j) ∧
        Bounds (D*(h/2^j)^(1+σ)) (Hinge.innerLink F h j)

def Leaves (F : Readout) (t : ℝ × ℝ → ℝ) : Prop :=
  ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ h ∈ Ioc (0:ℝ) ε, ∀ k : ℕ, 2*π/(2:ℝ)^k ≤ h^4 → ∀ i : ℕ,
      EndListed t h k i → End F h k i (D*(2*π/(2:ℝ)^k)^(1+σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
