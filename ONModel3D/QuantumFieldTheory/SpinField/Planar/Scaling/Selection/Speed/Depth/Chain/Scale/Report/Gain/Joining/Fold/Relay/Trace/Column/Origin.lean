module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial

/-! Restrict only the insertion to its original box. The outer labels and normalization already belong to the original physical layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Fold.Lag (normalize insertMarked core product)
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

open Exchange.Lift (view)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable [Nonempty A]

variable {E : ℤ → Expansion ℕ A X} {J : ℕ}
    {h : Layout.Context Q N J B n p R ρ F b ε r}
    {h₀ : Layout.Context Q N J B n 0 R ρ F b ε r}
    {H : ℝ}

local notation "S₀" => Layout.domain m J

theorem origin (h : Layout.Context Q N J B n 0 R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (w : (b.outer z).support) (lab : Fin 2 → A → ℝ)
    (hU : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (hE : E (-(J:ℤ)) = U (-(j:ℤ))) (hl : j^2 ≤ J^2)
    (V : X → X → Word A (j^2) → Direction) (x y : X) :
    let u := Raw.code b.unit (Layout.level F.ratio r i) w.val.val
    let T := table hU S₀ x
    T.law (Compare.fine h hi z w lab E s x *
      Record.original h T (Potential.Posterior.crop hl (V x y))) =
      insertMarked lab U s j u V x y := by
  intro u T
  rw [insertMarked,mul_comm _ (Lag.normalize lab U s j u x)]
  refine Raw.transfer hU hc x
    (Potential.Posterior.crop hl (V x y) ∘ crop (z := 0) (W := box (J^2))
      (Relative.Certificate.accessible h))
    (V x y ∘ core j u) _ (product j u lab) (Lag.normalize lab U s j u x) ?_ ?_
  · intro a
    refine congrArg (V x y) ?_
    funext t
    change a (0+t.val) = a t.val
    rw [zero_add]
  intro a
  rw [Raw.fine_eq]
  have htest {S : Finset Site} (f : (↥S → A) → ℝ) :
      Profile.test E s (-(J:ℤ)) f = Profile.test U s (-(j:ℤ)) f := by
    funext z
    simp only [Profile.test,hE]
  simp only [zero_add,Lag.normalize,htest]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
