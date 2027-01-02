module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey

/-! Keep one signed integer offset for the true insertion and the two paired holes. The radial exponent and the charge for the number of legs are fixed before selecting the excluded neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Reference Network PowerSeries WordJet
open Network.Flow.Mark (Book)
open Contact (Words)
open Magnetic.Word.Geometry (Ready)
open Meet (depth window)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {a : ℕ}

variable (l : Filter ℕ) (w : ℕ → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (K : Channel a A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (F : Flow.Frame κ) (b : Book κ) (ε : ℝ)

def Near : Prop :=
  ∀ k B L M : ℕ, ∃ α > (0:ℝ), ∃ E ≥ (1:ℝ), ∀ᶠ σ : ℝ in atTop, ∀ᶠ D in atTop,
  ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ u : Words t, Ready ε t j u →
    let p := Contact.marks b t j u
    let T := Survey.panel K (Y j) m p
    ∀ i : Survey.Index p,
    let d := (p.get i).2.1
    ∀ v : Site, ‖v‖ ≤ exp (L*(j:ℝ)) → ‖v‖ ≤ d*exp (-σ*window w s) →
    let h := max ‖v‖ 1
    testNorm k 1 (near T U s j (V s j) x y (p.get i).1 d i v) ≤
      exp (E*window w s) * (h^3)⁻¹ * (h/d)^α + exp (-(M:ℝ)*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
