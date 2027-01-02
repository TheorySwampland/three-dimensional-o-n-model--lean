module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record the exact exterior reading before clipping. A single cutoff works for every additional test with the allotted fourth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

variable {n D r : ℕ} {W C σ δ H Z ε : ℝ}
    (hb : Baseline U s (-(j:ℤ)))
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
local notation "Q₀" => TreeJet.table hb S x
local notation "Z₀" => Relay.center Q₀ (V x y ∘ crop hv)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "u₀" => magnetic T₀ U s j V x y c
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)ᶜ

def Raw (hb : Baseline U s (-(j:ℤ))) (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (mark : Fin 2 → A → ℝ) (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (σ W Z : ℝ) (r k n D : ℕ) : Prop :=
  let Q := TreeJet.table hb S x
  let T := Survey.panel K (shell m g (thickness 4 j)) mark p
  ∃ (I : Type) (_ : Fintype I) (P : Kernel (↥S → A) I) (f : I → Direction),
    Nonempty (Entry.Bundle K j (j*Entry.cost 1 j)
      (StatisticalMechanics.move c (box r) : Set Site)ᶜ P) ∧
    Preserved hb h mark x σ W c (report P f) ∧
    (∑ o, Q.charge P o * testNorm k 1 (f o)^n) ≤ Z^n ∧
    testNorm k 1 (magnetic T U s j V x y c -
      Q.law (report P f * Relay.center Q (V x y ∘ crop hv))) ≤ exp (-((D:ℝ)+1)*j)

def Clipping (Q : Model (↥S → A)) (k n j D : ℕ) (B δ H : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Kernel (↥S → A) I) (f : I → Direction)
    (Z : (↥S → A) → Direction), BoundedJet (baseline Q) k 4 (exp (H*j)) Z →
    (∑ o, Q.charge P o * testNorm k 1 (f o)^n) ≤ (B*exp (δ/2*j))^n →
    testNorm k 1 (Q.law (report P f * Z) -
      Q.law (report P (fun o => Density.Crop.cut B δ k j 1 (f o)) * Z)) ≤
      exp (-((D:ℝ)+1)*j)

variable {hb h x y V hv}

set_option maxHeartbeats 1800000 in
theorem Raw.clip {H₀ : ℝ} (hH : H ≤ H₀)
    (ha : Raw hb h mark hv V x y σ W (exp (C*W)*exp (δ/2*j)) r k n D)
    (hj : 1 ≤ j) (hC : 0 ≤ C*W)
    (hc : Clipping Q₀ k n j D (exp (C*W)) δ H₀)
    (hz : BoundedJet (baseline Q₀) k 4 (exp (H₀*j)) Z₀) :
    Reading hb h mark hv V x y σ W C δ H r k D := by
  obtain ⟨I,hi,P,f,hb',hp,hm,he⟩ := ha
  refine ⟨I,hi,P,f,fun o => Density.Crop.cut (exp (C*W)) δ k j 1 (f o),
    hb',hp,fun o => Density.Replacement.middle_bound hC k j _,?_,?_⟩
  · intro Z hz'
    have hl := hz'.mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) j)))
    exact (hc P f Z hl hm).trans (Real.exp_le_exp.mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) j]))
  exact Density.Replacement.join hj he (hc P f Z₀ hz hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
