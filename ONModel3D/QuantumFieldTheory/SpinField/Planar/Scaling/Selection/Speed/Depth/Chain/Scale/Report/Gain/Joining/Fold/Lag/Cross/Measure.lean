module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Word

/-! Read the weighted sum in the original locations with the volume of the exact frame level and the original finite set of marks. -/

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

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}
open Recovery.Letter (Word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem volume (hB : F.ratio.val = B) :
    Relay.volume B r.val i = (Layout.level F.ratio r i).val^3 := by
  rw [Relay.volume,← hB,mul_comm r.val]
  rfl

theorem lines (b : Book κ) (z : κ)
    (Q : TreeJet.Model (↥(Layout.domain m j) → A))
    (G : (b.outer z).support → (↥(Layout.domain m j) → A) → Direction)
    (X : (↥(Layout.domain m j) → A) → Direction) (ρ : ℝ) (o : ℕ) :
    coeff o (C ρ * Q.law (Compare.raw b z G * X)) =
      ∑ w : (b.outer z).support, Axis.weight b z w * coeff o (C ρ * Q.law (G w * X)) := by
  rw [Compare.raw,Compare.combine_mul,mul_sum,map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_left_comm,coeff_C_mul]
  rfl

theorem code (τ r : Spacing) (w : Mobius.Table.Outside) :
    Axis.list τ r (Flow.Pattern.inverted w) = Raw.code τ r w.val := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
