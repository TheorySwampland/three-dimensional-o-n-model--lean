module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Color

/-! Rotate the magnetic list and the centered box together. The original
denominators and the actual insertion remain in one finite law. -/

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

open Reconcile.Cubic (Whole Matching Colored sign)
open Lag.Puncture.Axial (law_swap center_swap)

variable [Nonempty A] {a : Group3}

theorem rotate_insert (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (hw : Whole β U s j n k) (hμ : Colored β μ) (hV : Fixed β k (V x y))
    (ht : box (j^2) ⊆ box n) (p : Matching a u v)
    (hu : ∀ i : Index u, (u.get i).1 ∈ box n) (hv : ∀ i : Index v, (v.get i).1 ∈ box n) :
    Same k (Lag.insertMarked μ U s j v V x y)
      (C (sign a u) * Lag.insertMarked μ U s j u V x y) := by
  let Q := table hb (box n) x
  let W := V x y ∘ project ht
  have hi (z : Word A n) : Same k (W (carryWord β a n z)) (W z) :=
    hV a (project ht z)
  rw [← on_box hb hc hv ht,← on_box hb hc hu ht]
  change Same k (Q.law _) (C (sign a u) * Q.law _)
  rw [mul_comm (C (sign a u)),← Q.law_mul]
  refine law_swap (Q := Q) (k := k) (e := carryWord β a n) (hw.ray a x) fun z => ?_
  change Same k
    (source μ U s j x v hv (carryWord β a n z) * Relay.center Q W (carryWord β a n z))
    ((source μ U s j x u hu z * Relay.center Q W z) * C (sign a u))
  rw [p.source hμ x hu hv,mul_assoc,mul_comm (C (sign a u))]
  exact Same.mul (Same.mul (fun _ _ => rfl) (center_swap Q hi z)) (fun _ _ => rfl)

theorem abs_sign (a : Group3) (u : List Signal.Mark) : |sign a u| = 1 := by
  rw [sign,Finset.abs_prod]
  exact prod_eq_one fun _ _ => Network.Flow.Mark.Orbit.abs_sign a.2 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
