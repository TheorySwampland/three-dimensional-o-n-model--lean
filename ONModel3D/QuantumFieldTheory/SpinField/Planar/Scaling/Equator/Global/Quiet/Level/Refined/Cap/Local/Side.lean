module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Prism
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Edge
import Mathlib.Tactic.Linarith

/-! The one-sided energy is affine in the vector functional
restricted to the slightly enlarged side. Although the same cuts
are used in all four states, their primitives may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together reading)
open Refined.Valuation (Grid four)
open Refined.Parity (Bounded)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X Y : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x y u v Ω : H} {wide : ι → ι → Prop}
    {P Q R : VonNeumannAlgebra H} {p : Grid ι} {f g l r : Finset ι → ℝ}

def side (M : Finset ι → VonNeumannAlgebra H) (X Y : Finset ι)
    (P Q R : VonNeumannAlgebra H) (p : Grid ι) (x Ω : H) (f : Finset ι → ℝ) :=
  (rail P Q R x Ω + Corner.Mix.reading (M ∅) x Ω + four (p.energy f) ∅ X Y)/2

structure Setting (M : Finset ι → VonNeumannAlgebra H) (X Y : Finset ι)
    (P Q R : VonNeumannAlgebra H) (Ω : H) : Prop where
  ladder : Ladder P Q R Ω
  base : Parity.Bounded M Ω
  start : M ∅ ≤ P
  apart : Apart (M ∅) Q
  strip : M (X ∪ Y) ≤ R

structure Input (M : Finset ι → VonNeumannAlgebra H) (X Y : Finset ι)
    (P Q R : VonNeumannAlgebra H) (x Ω : H) (wide : ι → ι → Prop) (f : Finset ι → ℝ) : Prop where
  ready : Ready P Q R x Ω
  prism : Prism M x Ω wide (X ∪ Y) f

variable [TopologicalSpace.SeparableSpace H]

theorem Setting.affine (m : Setting M X Y P Q R Ω) (hd : ∀ i, ¬wide i i)
    (hp : ∀ i j, p.separated i j → wide i j) (e : Together R x y u v)
    (a : Input M X Y P Q R x Ω wide f) (b : Input M X Y P Q R y Ω wide g)
    (c : Input M X Y P Q R u Ω wide l) (d : Input M X Y P Q R v Ω wide r) :
    side M X Y P Q R p x Ω f + side M X Y P Q R p y Ω g =
      side M X Y P Q R p u Ω l + side M X Y P Q R p v Ω r := by
  have h₁ := m.ladder.sum m.base.vacuum e a.ready b.ready c.ready d.ready
  have h₂ := empty_sum m.ladder m.base.vacuum.unit m.start m.apart (m.base.matrix _)
    e a.ready b.ready c.ready d.ready
  have h₃ {U : Finset ι} (hu : U ⊆ X ∪ Y) :=
    energy m.base hd hp (e.mono m.strip) a.prism b.prism c.prism d.prism hu
  simp only [side,four,empty_union]
  linarith only [h₁,h₂,h₃ (empty_subset _),h₃ subset_union_left,h₃ subset_union_right,h₃ Subset.rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
