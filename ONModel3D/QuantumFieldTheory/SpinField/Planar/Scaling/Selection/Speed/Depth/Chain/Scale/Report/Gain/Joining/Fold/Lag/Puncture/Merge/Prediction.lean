module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Thickness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase

/-! The two predictions come from one outer annulus of the measured table. The gain exponent is fixed before the positive-order cost, the annular norm, and the truncation of the physical charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference PowerSeries WordJet TreeJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j m k P M : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {x y : X} {mark : Fin 2 → A → ℝ}
    {τ ε B H E L ρ a : ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Relay.Layout (domain Placed)
open Survey (Index shell thickness)
open Recovery.Letter (Word)

def Outputs (hb : Baseline U s (-(j:ℤ))) (mark : Fin 2 → A → ℝ)
    (V : X → X → Word A (j^2) → Direction) (x y : X)
    (k c N : ℕ) (τ θ ε α G μ : ℝ) (hk : Meet.Mixing.Interior K)
    (z v : Site) (d R : ℕ) (i : Fin 2)
    (hz : z ∈ domain m (c*j))
    (hv : StatisticalMechanics.move (z+v) (box (j^2)) ⊆ domain m (c*j))
    (hR : Placed m N (c*j) R z) : Prop :=
  let Q := table hb (domain m (c*j)) x
  let u := Relay.Positive.divisor mark U s (-(j:ℤ)) x d
  let M := fun a : ↥(domain m (c*j)) → A => Exchange.Lift.read mark u i (a ⟨z,hz⟩)
  let Z := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hv)
  let D := (TreeJet.Layout.outer m ((c*j)^N) R z : Set Site)
  let r := Arm.test θ k j
  let h := max ‖v‖ 1
  ∃ f g : TreeJet.Entry.Output A (TreeJet.Layout.report m ((c*j)^N) R z) → Direction,
    Prediction Q k r D (hR.sample hk) (M*Z) f (exp (G*j)) (exp (-μ*j)) ∧
    Prediction Q k r D (hR.sample hk) M g (exp (G*j)) (exp (-μ*j)) ∧
    Wedge.area Q (hR.sample hk) k r f g ≤
      exp (ε*j) * (h^3)⁻¹ * (h/d)^α + exp (-μ*j)

def Predicted (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A) (g : ℕ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (hb : ∀ s n, Baseline U s n) : Prop :=
  ∀ k : ℕ, ∃ α ∈ Set.Ioc (0:ℝ) 1, ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∀ c ≥ 1, ∀ P ≥ 4*N+10,
    ∀ θ > (0:ℝ), ∀ ε > (0:ℝ), ∀ C ≥ (16:ℝ), ∀ δ > (0:ℝ), ∀ L : ℕ,
    ∃ τ₀ > (0:ℝ), ∀ τ ∈ Set.Ioc (0:ℝ) τ₀,
    ∃ G ≥ (1:ℝ), ∃ D ≥ (16:ℝ), ∀ μ ≥ (0:ℝ), ∀ᶠ a : ℕ × ℕ in late l T,
    let j := a.2
    ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ p : List Signal.Mark, ∀ hr : Expense.Record K g j p,
    ∀ i : Index p, ∀ v : Site, ‖v‖ ≤ exp (L*(j:ℝ)) →
    let z := (p.get i).1
    let d := (p.get i).2.1
    let n := small P j v
    let R := large C d
    exp (δ*j) ≤ d → D*(n:ℝ) ≤ R → 0 < R → (d:ℝ) ≤ 2*C*R →
    (n:ℝ) ≤ (j:ℝ)^(P+1)*max ‖v‖ 1 → Placed m N (c*j) n z →
    ∀ hR : Placed m N (c*j) R z, ∀ hz : z ∈ domain m (c*j),
    ∀ hv : StatisticalMechanics.move (z+v) (box (j^2)) ⊆ domain m (c*j),
      Outputs (hb a.1 (-(j:ℤ))) mark (V a.1 j) x y k c N τ θ ε α G μ hr.interior
        z v d R (p.get i).2.2 hz hv hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
