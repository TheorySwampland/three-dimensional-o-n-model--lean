module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Kernel
public import Mathlib.Order.Filter.Lift

/-! Two orders for resolving the four radii. In the first order the
inner endpoint stays put until all other scales have been resolved.
In the second, both endpoints go first. The second order also retains
a fixed intermediate scale on which to test the two weak limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair Book)
open Ordered (Shape Budget Gap)
open Window (Patch Item Bounded region Valid bill Comparison)
open Weak (Safe End System first)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

def press (H : ℝ) (x : Pair) : Filter (Patch H) :=
  (𝓝 x).lift' fun E => {Y | region Y.Y ⊆ E}

def Room (H : ℝ) (x : Pair) := ∀ᶠ y in 𝓝 x, Shape H y

def triple (F : System) (A B C : End) (P X Y Q : Pair) :=
  F A P X * F B X Y * F C Y Q

def chain (F : System) (Z A B D : End) (P X Y Q : Pair) :=
  triple F (Z.ratio A) (A.ratio B) (B.ratio D) P X Y Q

def block (F : System) (C D A B : End) (P X Y Q : Pair) :=
  triple F (A.times C) (A.ratio B) (B.ratio D) P X Y Q

def test (F : System) (C D B : End) (P X Y Q : Pair) :=
  triple F C B (B.ratio D) P X Y Q

abbrev Table (H : ℝ) := ℝ → ℝ → Item H → Item H → ℝ
abbrev Label (H : ℝ) := Option End × Patch H

def path : Option End → Ultrafilter ℝ
  | none => pure 1
  | some A => A.path

def target {H : ℝ} (w : Label H) (r : ℝ) : Item H := (r⁻¹,w.2)

def charge (μ : FieldLaw 2) (Δ H B : ℝ) (w : Label H) := bill μ Δ H B (1,w.2)

structure Family (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ α H B : ℝ)
    (P Q : Pair) (G : Table H) : Prop where
  bounded : ∀ p q, Bounded (bill μ Δ H B) (G p q)
  compare : ∀ p q, 0 < p → 0 < q → Comparison ν z Δ α H B p q P Q (G p q)

structure Ratios {ι : Type} (l : Filter ι) (p s t q : ι → ℝ) (A B C : End) : Prop where
  pos : ∀ᶠ i in l, 0 < p i ∧ 0 < s i ∧ 0 < t i ∧ 0 < q i
  left : Tendsto (fun i => p i / s i) l A.F
  middle : Tendsto (fun i => s i / t i) l B.F
  right : Tendsto (fun i => t i / q i) l C.F

abbrev QuadIndex := ℝ × ((ℝ × ℝ) × ℝ)
abbrev SplitIndex := (ℝ × ℝ) × (ℝ × ℝ)

def inside (Z A B D : End) : Filter QuadIndex :=
  Z.F.curry ((A.F.curry B.F).curry D.F)

def outside (C D : End) (A B : Option End) : Filter SplitIndex :=
  ((path A : Filter ℝ).curry (path B : Filter ℝ)).curry (C.F.curry D.F)

structure Symmetry (F : System) : Prop where
  cycle : ∀ Z A B D, ∀ {P X Y Q : Pair}, Safe P → Safe X → Safe Y → Safe Q →
    chain F Z A B D P X Y Q = chain F Z B A D P Y X Q
  swap : ∀ C D A B, ∀ {P X Y Q : Pair}, Safe P → Safe X → Safe Y → Safe Q →
    block F C D A B P X Y Q = block F C D B A P Y X Q
  flat : ∀ C D A B, ∀ {P X Y Q T : Pair}, Safe P → Safe X → Safe Y → Safe Q → Safe T →
    block F C D A A P X X Q * block F C D B B P Y Y Q =
      (block F C D A B P X Y Q)^2 →
    test F C D A P T X Q * block F C D B B P Y Y Q =
      test F C D B P T Y Q * block F C D A B P X Y Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
end
