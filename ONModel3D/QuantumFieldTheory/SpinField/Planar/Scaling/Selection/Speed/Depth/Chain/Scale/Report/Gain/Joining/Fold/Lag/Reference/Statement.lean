module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut

/-! Record the two normalizations and responses at their oriented offsets. The same scalar insertion and central mark occur in all comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Filter Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j m : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X}

def Reads (hb : Baseline U s (-(j:ℤ))) (mark : Fin 2 → A → ℝ)
    (V : X → X → (Recovery.Letter.Word A (j^2)) → Direction) (x y : X) (i : Survey.Index p)
    (v : Site) (k : ℕ) (δ : ℝ) (h : Survey.sites K Y p ⊆ S)
    (hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S)
    (hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S)
    (hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S)
    (g : Direction → Direction) : Prop :=
  let Q := table hb S x
  let u := reciprocal (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)) x
  let f := point mark u (p.get i).2.2 (S := S)
  let M := f ⟨(p.get i).1,h (Survey.included K Y p i (by simp [Survey.support]))⟩
  let V₀ := Relay.center Q ((g ∘ V x y) ∘ crop hc)
  let Rplus := f ⟨_,hplus⟩
  let Rminus := f ⟨_,hminus⟩
  let T := Survey.panel K Y mark p
  (testNorm k 1 (1 - Q.law (Rplus * M)) ≤ δ ∧
    testNorm k 1 (reference T U s j V x y v i - Q.law (Rplus * (M * V₀))) ≤ δ) ∧
  (testNorm k 1 (1 - Q.law (Rminus * M)) ≤ δ ∧
    testNorm k 1 (reference T U s j V x y (Survey.axis (p.get i).2.1 + v) i -
      Q.law (Rminus * (M * V₀))) ≤ δ)

def Clipped (hb : Baseline U s (-(j:ℤ))) (mark : Fin 2 → A → ℝ)
    (V : X → X → (Recovery.Letter.Word A (j^2)) → Direction) (x y : X) (i : Survey.Index p)
    (v : Site) (k : ℕ) (τ δ : ℝ) (h : Survey.sites K Y p ⊆ S)
    (hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S)
    (hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S)
    (hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S) : Prop :=
  Reads hb mark V x y i v k δ h hc hplus hminus (Relay.Truncate.cut k (Real.exp (τ*j)))

set_option maxHeartbeats 1100000 in
def Positions (K : Channel (width m) A) (hb : Baseline U s (-(j:ℤ)))
    (mark : Fin 2 → A → ℝ) (V : X → X → (Recovery.Letter.Word A (j^2)) → Direction)
    (x y : X) (d₀ N k : ℕ) (τ δ : ℝ) : Prop :=
  ∀ Y : Signal.Mark → ℕ × Finset Site, ∀ p : List Signal.Mark, ∀ i : Survey.Index p,
    d₀ ≤ (p.get i).2.1 → ∀ v : Site, ∀ h : Survey.sites K Y p ⊆ box N,
    ∀ r : Room N j (p.get i).1 (p.get i).2.1 v,
      Clipped (m := m) (s := s) (j := j) (K := K) (Y := Y) (p := p) (S := box N)
        hb mark V x y i v k τ δ h (Room.target r).2 (Room.plus r) (Room.minus r)

set_option maxHeartbeats 1100000 in
def References (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → (Recovery.Letter.Word A (j^2)) → Direction)
    (hb : ∀ s n, Baseline U s n) : Prop :=
  ∀ k c : ℕ, ∀ M : ℝ, ∀ τ > (0:ℝ), ∃ d₀ : ℕ,
    ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Positions (A := A) (X := X) (U := U) (m := m) (s := z.1) (j := z.2) K (hb z.1 (-(z.2:ℤ)))
        mark (V z.1 z.2) x y d₀ (Relay.Layout.size m (c*z.2)) k τ (Real.exp (-M*z.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
