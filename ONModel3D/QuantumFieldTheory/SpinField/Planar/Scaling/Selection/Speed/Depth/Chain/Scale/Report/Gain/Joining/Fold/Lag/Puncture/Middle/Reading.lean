module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density

/-! Record both the old public outputs and the one optional new gate. The inserted function and the cropped exterior share an ambient signed table. -/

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

def reduced (σ W : ℝ) (a : Signal.Mark) : Signal.Mark :=
  (a.1,⌊(a.2.1:ℝ)*exp (-σ*W)⌋₊,a.2.2)

def ring (m g j : ℕ) (σ W : ℝ) (a : Signal.Mark) :=
  shell m (max g 16) (thickness 4 j) (reduced σ W a)

def retained (h : Survey.sites K Y₀ p ⊆ S) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (E : Finset (Index p)) :=
  let T := Survey.panel K Y₀ mark p
  report (Density.Still.channel h) (fun o => ∏ i ∈ E,
    T.leg (Profile.test U s (-(j:ℤ))) o i x)

def shifted (hb : Baseline U s (-(j:ℤ))) (h : Survey.sites K Y₀ p ⊆ S)
    (mark : Fin 2 → A → ℝ) (x : X) (σ W : ℝ) (i : Index p)
    (hi : Entry.support K (ring m g j σ W (p.get i)) ⊆ S) :=
  let Q := TreeJet.table hb S x
  let R := Entry.sample K (ring m g j σ W (p.get i)) hi
  let hz : (p.get i).1 ∈ S := h (Survey.included K Y₀ p i (by simp [Survey.support]))
  let M := fun a : ↥S → A => original mark U s j x (p.get i) (a ⟨(p.get i).1,hz⟩)
  retained h mark U s x (univ.erase i) * report R (Condition.forecast Q R M)

def Preserved (hb : Baseline U s (-(j:ℤ))) (h : Survey.sites K Y₀ p ⊆ S)
    (mark : Fin 2 → A → ℝ) (x : X) (σ W : ℝ) (c : Site) (O : (↥S → A) → Direction) : Prop :=
  ((∀ i : Index p, distant g c (p.get i)) ∧ O = retained h mark U s x univ) ∨
    ∃ i : Index p, ¬ distant g c (p.get i) ∧
      ∃ hi : Entry.support K (ring m g j σ W (p.get i)) ⊆ S, O = shifted hb h mark x σ W i hi

def Reading (hb : Baseline U s (-(j:ℤ))) (h : Survey.sites K Y₀ p ⊆ S)
    (mark : Fin 2 → A → ℝ) (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (σ W C δ H : ℝ) (r k D : ℕ) : Prop :=
  let Q := TreeJet.table hb S x
  let Z := Relay.center Q (V x y ∘ crop hv)
  let T := Survey.panel K Y₀ mark p
  ∃ (I : Type) (_ : Fintype I) (P : Kernel (↥S → A) I) (f₀ f : I → Direction),
    Nonempty (Entry.Bundle K j (j*Entry.cost 1 j)
      (StatisticalMechanics.move c (box r) : Set Site)ᶜ P) ∧
    Preserved hb h mark x σ W c (report P f₀) ∧
    (∀ i, testNorm k 1 (f i) ≤ exp (C*W + δ*j)) ∧
    (∀ Z' : (↥S → A) → Direction, BoundedJet (baseline Q) k 4 (exp (H*j)) Z' →
      testNorm k 1 (Q.law (report P f₀ * Z') - Q.law (report P f * Z')) ≤ exp (-(D:ℝ)*j)) ∧
    testNorm k 1 (magnetic T U s j V x y c - Q.law (report P f * Z)) ≤ exp (-(D:ℝ)*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
