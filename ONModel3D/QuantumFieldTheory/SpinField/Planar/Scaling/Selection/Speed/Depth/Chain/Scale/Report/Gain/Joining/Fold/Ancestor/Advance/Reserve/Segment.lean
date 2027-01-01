module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Bill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep the same test sequence in the time contraction, spatial localization and signed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table)
open Marginal
open Update (Layers)
open Real (exp)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M n k r J t : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q : ℕ → Letters A} {hq : ∀ i S x, 0 < entries (q i) S x}
    {H : ℕ → ℕ → Layers A} {B D c δ : ℝ}
    {G : ℕ → Word A M → Direction}

variable [Nonempty A] {Z : ℕ → (Word A M → Direction) → ℝ}

local notation "μ" => fun i => table (q i) (hq i) (box M)
local notation "s₀" => order k r 0
local notation "s₁" => 2*(2*s₀)
local notation "s₂" => 2*(2*s₁)

def gapOrder (k r : ℕ) := 2*(2*order k r 0)

def weightOrder (k r J : ℕ) := max (2*(2*J)) (demand k (gapOrder k r))

theorem weight_two (k r : ℕ) (hJ : 0 < J) : 2 ≤ weightOrder k r J :=
  (show 2 ≤ 2*(2*J) by omega).trans (le_max_left ..)

def Propagation (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
    (H : ℕ → ℕ → Layers A) (k r J t n : ℕ) (hn : n ≤ M) (B δ : ℝ)
    (Z : ℕ → (Word A M → Direction) → ℝ) : Prop :=
  ∀ (G : ℕ → Word A M → Direction) (g₀ : Word A n → Direction) (U : ℝ), 0 < U →
    G 0 = crop hn g₀ → BoundedJet (table (q 0) (hq 0) (box M)) k J U (G 0) →
    (∀ i < t, G (i+1) = nextTest hc (hq i) (H i) (G i)) →
    let s := gapOrder k r
    (∀ i < t, BoundedJet (table (q i) (hq i) (box M)) k (2*(2*s)) (B*U) (G i)) ∧
    (∃ v : Direction, BoundedJet (table (q t) (hq t) (box M)) k (2*(2*s))
      (B*U*δ) (fun x => G t x - v)) ∧
    Nearby hq k s t (B*U) (B*U*δ) G ∧
    ∀ i < t, |Z (i+1) (G (i+1)) - Z i (G i)| ≤ B*U*δ

def Segment (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
    (H : ℕ → ℕ → Layers A) (k r J t n : ℕ) (hn : n ≤ M) (B c : ℝ)
    (Z : ℕ → (Word A M → Direction) → ℝ) : Prop :=
  (∀ i < t, K.push (q i) = q (i+1)) ∧
  (∀ i ≤ t, Weights (hq i) (H i) k (weightOrder k r J) m M B) ∧
  (∀ i < t, Leakage (hq i) (H i) k (gapOrder k r) m M B c) ∧
  (∀ i < t, Sheet.Ready hc (hq i) (hq (i+1)) (H i) (H (i+1))
    (Exterior.read (box (n/4)) : Word A M → _) k (order k r 0) (B*exp (-(c*t))) B) ∧
  (∀ (g : Word A M → Direction) (U : ℝ), BoundedJet (table (q t) (hq t) (box M)) k r U g →
    |Z t g| ≤ B*U) ∧
  Propagation hc hq H k r J t n hn B (exp (-(c*t))) Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
