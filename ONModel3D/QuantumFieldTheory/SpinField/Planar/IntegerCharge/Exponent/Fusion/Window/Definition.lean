module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Packet

/-! A window in shape coordinates is sampled separately on every shell.
Its two identical copies require only one ordinary fourth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair green)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open Ordered

structure Patch (H : ℝ) where
  Y : Tests
  good : Good Y
  shell : ∀ X ∈ region Y, Shape H X

def Fits (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ : ℝ) (k : ℕ) (s : ℝ) (W : Plan) (Y : Tests) : Prop :=
  W.Inside k ((fun x : Pair => s • x) '' region Y) ∧
    energy ν z k W ≤ cost μ Y * (green Δ s)^2

abbrev Item (H : ℝ) := ℝ × Patch H

def Valid (H p s q : ℝ) := 0 < s ∧ Gap H p s ∧ Gap H s q

def actual (ν : State) (z : UnitFn) (Δ α : ℝ) (P Q : Pair) (p q s t : ℝ)
    (k : ℕ) (W V : Plan) :=
  form ν z k (p • P) (q • Q) W V /
    (fee Δ α p q * (green Δ s)^2 * (green Δ t)^2)

def normFee (Δ H B : ℝ) := (1+8*Estimate.ratio Δ (spread H))*B^2

def loss (Δ H B s t : ℝ) := charge Δ H B * (s/t)^(2*Δ)

structure Bounded {I : Type} (d : I → ℝ) (K : I → I → ℝ) : Prop where
  pos : Gram.PSD K
  symm : ∀ i j, K i j = K j i
  bound : ∀ i, K i i ≤ d i

def bill (μ : FieldLaw 2) (Δ H B : ℝ) (w : Item H) :=
  normFee Δ H B * cost μ w.2.Y

def Comparison (ν : State) (z : UnitFn) (Δ α H B p q : ℝ) (P Q : Pair)
    (K : Item H → Item H → ℝ) : Prop :=
  ∀ i j : Item H, Valid H p i.1 q → Valid H p j.1 q → Gap H i.1 j.1 →
    ∀ a r : ℝ, (∀ X ∈ region i.2.Y, ∀ Y ∈ region j.2.Y,
      |combo ν z α p i.1 j.1 q P X Y Q - a| < r) →
    |K i j - a| ≤ r + loss Δ H B i.1 j.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
end
