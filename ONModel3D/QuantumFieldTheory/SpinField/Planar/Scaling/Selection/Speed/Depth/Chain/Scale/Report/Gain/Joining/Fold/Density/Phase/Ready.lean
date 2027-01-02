module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData

/-! Replace the lower row of every retained term by the same signed column. The upper arm keeps its original exterior and its measured inverse Gram matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Flow.Mark (Book)
open WordJet
open scoped Classical Topology

variable {X ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Critical PowerSeries
open Relay.Era (value recent arm)
open Relay.Era.Middle (Priced Approximation)
open Real (exp)
variable {l : Filter ℕ} {w : ℕ → ℝ} {b : Book κ} {B : F.Solvable ι N r o V}
    {G : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))}

def spread (B : F.Solvable ι N r o V)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (P : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (s : ℕ) (v : ℤ) (x y : X) (i : ℕ) (c : κ) (q : ℕ) :=
  ∑ a, B.spread (c,a) * column R P (v-(i*F.long:ℕ)) s q (fun _ => x) y a

def Ready (w : ℕ → ℝ) (b : Book κ) (B : F.Solvable ι N r o V)
    (G : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (P : Family ℕ X (X →L[ℝ] (ι → ℝ))) (H L : ℝ)
    (k M s j : ℕ) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
  ∀ {Ω : Type} [Fintype Ω] (S : Relay.System Ω κ) (β : ℝ) (r₀ : Spacing)
    (O X₀ : Ω → Direction) (Y : Direction) (n m : ℕ) (v : ℤ)
    {ρ χ σ : ℝ} {J : ℕ}, 0 ≤ ρ → ρ < 1 → m ≤ n →
    (v.natAbs:ℝ) ≤ L*window w s → r₀.val*F.ratio.val^n = F.period^v*F.period^j →
    Priced F ρ χ H L (window w s) σ (w s^(M+1)) j J k m →
    (∀ i < n, ∀ c q, q ≤ k → |coeff q (S.column β r₀.val X₀ i c) -
      Lag.Axis.observable b G s j (Relay.Layout.level F.ratio r₀ i) c x y q| ≤
      exp (-1*(j:ℝ))) →
    (∀ q ≤ k, Relay.Era.Estimate S β r₀.val O X₀ n q ρ
      (Relay.Era.Middle.allowance H (window w s) * exp (4*σ*J))) →
    Approximation F S β r₀.val O X₀ Y j n m k v (w s^(M+1)) →
    ∀ q ≤ k, |coeff q (C ((F.period^j)^3) * Y) -
      ((F.period^v)^3)⁻¹ * recent (arm S β O n) (spread B R P s v x y) m q| ≤ w s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
