module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope

/-! After fixing the word size budget, increase the observation depth. The ambient volume, cutoff and error tolerance remain free in this order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Finset Network Reference TreeJet
open Network.Flow.Mark (Book)
open Meet (depth window)
open Magnetic.Word.Geometry (Ready)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → WordJet.Direction)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (F : Flow.Frame κ) (b : Book κ) (α : ℝ)
    (hbase : ∀ s n, Baseline U s n)

def Prepared : Prop :=
  ∀ B : ℕ, ∀ᶠ D : ℕ in atTop, ∀ k C A₀ : ℕ, ∀ τ > (0:ℝ), ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ u, Ready α t j u →
      let p := Contact.marks b t j u
      let S := Relay.Layout.domain m (C*j)
      let Y := shell m g (thickness 4 j)
      ∀ h : Survey.sites K Y p ⊆ S,
      ∀ {c : Site} (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S),
      ∀ i : Index p, ¬ distant g c (p.get i) →
        Matched (hbase s (-(j:ℤ))) K Y mark p h hv (V s j) x y i k τ A₀

def Released : Prop :=
  ∀ B : ℕ, ∀ᶠ D : ℕ in atTop, ∀ k C A₀ : ℕ, ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ u, Ready α t j u →
      let p := Contact.marks b t j u
      let S := Relay.Layout.domain m (C*j)
      let Y := shell m g (thickness 4 j)
      Survey.sites K Y p ⊆ S → ∀ {c : Site}, StatisticalMechanics.move c (box (j^2)) ⊆ S →
      (∀ i : Index p, distant g c (p.get i)) →
        Outside K Y mark p U s j (V s j) x y c k A₀

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def Matching (N : ℕ → ℕ) (P : ℕ → ℝ) (q : ℕ → ℤ → Letters A) (C₀ : ℝ) : Prop :=
  ∀ k C A₀ : ℕ, ∀ τ > (0:ℝ), ∃ r ≥ 2, ∃ d : ℕ, ∀ᶠ s in l,
    ∀ t : F.Tone, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N s), d ≤ j →
    ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Relay.Layout.domain m (C*j)
    let Y := shell m g (thickness 4 j)
    Homogeneous (q s (-(j:ℤ))) → ∀ h : Survey.sites K Y p ⊆ S,
    ∀ {c : Site} (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S),
    ∀ V₁ : X → X → (↥(box (j^2)) → A) → WordJet.Direction,
      Potential.Posterior.Envelope (q s (-(j:ℤ))) k (2*r) (exp (τ/2*j)) (V₁ x y) →
      ((∀ i : Index p, distant g c (p.get i)) →
        Outside K Y mark p U s j V₁ x y c k A₀) ∧
      ∀ i : Index p, ¬ distant g c (p.get i) →
        Matched (hbase s (-(j:ℤ))) K Y mark p h hv V₁ x y i k τ A₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
