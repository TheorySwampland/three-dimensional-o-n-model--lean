module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable

/-! Unfold the physical fine amount at the original center without moving any coefficient or reference between sites. -/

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

variable [Nonempty A]

theorem fine (h : Layout.Context Q N j B n 0 R ρ F b ε r) (hi : i ≤ n)
    (hp : ‖(0:Site)‖ ≤ width m) (hB : F.ratio.val = B)
    (hU : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (lab : Fin 2 → A → ℝ) (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (x y : X) (z : κ) (o : ℕ) :
    Record.amount h hi hp (table hU (Layout.domain m j) x) lab U s x
      (V s j x y) z true o =
    Axis.observable b (fun s j u => insertMarked lab U s j u (V s j)) s j
      (Layout.level F.ratio r i) z x y o := by
  rw [Record.amount,Record.observable,ite_eq_left rfl,volume hB,lines,
    Axis.observable,Axis.rear,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [child h hi z w lab hU hc (V s j) x y,code,coeff_C_mul,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
