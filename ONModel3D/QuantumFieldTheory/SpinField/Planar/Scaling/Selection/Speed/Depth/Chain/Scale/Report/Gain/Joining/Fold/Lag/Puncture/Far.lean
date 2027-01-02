module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Near

/-! Estimate the magnetic response and the reference contribution to the whole word on the same distant region. The terminal depth is still free after the far radius is chosen. -/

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

def Far : Prop :=
  ∀ k B L M : ℕ, ∃ α > (0:ℝ), ∃ E ≥ (1:ℝ), ∀ᶠ σ : ℝ in atTop, ∀ᶠ D in atTop,
  ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ u : Words t, Ready ε t j u →
    let p := Contact.marks b t j u
    let T := Survey.panel K (Y j) m p
    let R := F.period^j * exp (E*window w s)
    ∀ c : Site, R*exp (σ*window w s) ≤ ‖c‖ → ‖c‖ ≤ exp (L*(j:ℝ)) →
    let A₀ := exp (E*window w s) * (‖c‖^3)⁻¹ * (R/‖c‖)^α + exp (-(M:ℝ)*j)
    testNorm k 1 (magnetic T U s j (V s j) x y c) ≤ A₀ ∧
    ∀ i : Survey.Index p, testNorm k 1
      (C (1/2:ℝ)*T.series (Profile.test U s (-(j:ℤ))) x *
        reference T U s j (V s j) x y c i) ≤ A₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
