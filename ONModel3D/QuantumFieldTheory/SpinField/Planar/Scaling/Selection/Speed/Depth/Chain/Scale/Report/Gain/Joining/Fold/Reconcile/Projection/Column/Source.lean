module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Fixed

/-! Read a marked insertion on any larger cylinder. This retains the
mass of the finite law in the vacuum subtraction, including its
positive orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset Reference WordJet PowerSeries
open Meet (PositiveScale)
open Meet.Weight (actual)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Expense (Same)
open scoped Classical
open Lag.Puncture (source)
open Survey (Index)
open TreeJet (Baseline Consistent table)
open Meet.Reading (project)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {s j n k : ℕ} {u v : List Signal.Mark}
    {V : X → X → Word A (j^2) → Direction} {x y : X}

variable [Nonempty A]

theorem on_box (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    {T : Finset Site} (hu : ∀ i : Index u, (u.get i).1 ∈ T) (ht : box (j^2) ⊆ T)
    (μ : Fin 2 → A → ℝ) (V : X → X → Word A (j^2) → Direction) (x y : X) :
    let Q := table hb T x
    Q.law (source μ U s j x u hu * Relay.center Q (V x y ∘ project ht)) =
      Lag.insertMarked μ U s j u V x y := by
  intro Q
  rw [Lag.insertMarked,mul_comm _ (Lag.normalize μ U s j u x)]
  refine Relay.Raw.transfer hb hc x _ (V x y ∘ Lag.core j u) _ (Lag.product j u μ)
    (Lag.normalize μ U s j u x) (fun _ => rfl) ?_
  intro a
  rw [source,Lag.product,Lag.normalize,map_prod,← prod_mul_distrib]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
