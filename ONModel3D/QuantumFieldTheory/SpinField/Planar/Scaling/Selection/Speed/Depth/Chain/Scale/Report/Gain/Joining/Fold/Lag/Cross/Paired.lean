module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Cut

/-! Both physical rows are read in one and the same cell, with all children and the measured charge already in the coordinates of the current visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Relay
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Paired (l : Filter ℕ) (T : ℕ → ℕ) (Q : Channel (width m) A)
    (F : Flow.Frame κ) (b : Book κ) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction)
    (Y : ℕ → X → X → Band.Field κ) : Prop :=
  ∀ k K N : ℕ, 1 ≤ K → 1 ≤ N → ∀ᶠ z : ℕ × ℕ in late l T,
    ∀ hU : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
    ∀ i n, Band.Cut F K z.2 i n →
    ∀ {B : ℕ}, F.ratio.val = B → ∀ {R ρ : Spacing} {ε : ℝ},
    ∀ (H : ∀ u : ↥(box m), Layout.Context Q N z.2 B n u.val R ρ F b ε
      (Axis.scale F (i+n*F.long) z.2)) (hp : ∀ u : ↥(box m), ‖u.val‖ ≤ width m),
      let T₀ : TreeJet.Model (↥(Layout.domain m z.2) → A) :=
        TreeJet.table (U := U) (s := z.1) (n := -(z.2:ℤ)) hU (Layout.domain m z.2) x
      Record.Compatible (I := ↥(box m)) (Y := ↥(box m)) (n := n)
        (fun (u : ↥(box m)) (q : Fin (n+1)) => Record.amount (H u) (Nat.le_of_lt_succ q.isLt) (hp u)
          T₀ lab U z.1 x (W z.1 z.2 x y))
        F (Y z.1 x y) z.2 i k id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
