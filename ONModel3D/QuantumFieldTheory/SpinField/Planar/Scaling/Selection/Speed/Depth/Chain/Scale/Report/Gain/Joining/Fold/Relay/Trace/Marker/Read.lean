module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Restore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clip the direct conditional reading without changing its degree-zero coefficient. The same clipping threshold controls the weighted high coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Filter Finset PowerSeries WordJet TreeJet
open Exchange.Projection (Bounds)
open Exchange.Cost (Rate)
open Wedge (Matches tolerance)
open Real (exp)
open scoped Classical Topology

variable {A I J O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    {S : Finset Site} {k j : ℕ} {q : Bounds k} {D : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J}
    {V : Kernel (↥S → A) I} {Y : Kernel (↥S → A) O}
    {u : I → Direction} {v : O → Direction}

variable {p : Rate k} {U : Set Site} {C M ε χ : ℝ}

theorem read (b : Positive.Budget p j C M ε χ)
    (h : TreeJet.Pair Q k (p.s j) D (report V u) (report Y v) (p.M j) (p.η j))
    (ht : T.Uses Dᶜ)
    (ha : Q.Accurate T Y (Expense.empty _) k (p.s j) (tolerance k) (p.τ j))
    (hs : Q.Faithful T k (p.s j) (tolerance k) (p.τ j))
    (hp : Positive.Tested Q T V U k (p.s j) (tolerance k) (p.τ j))
    (hu : ∀ i, testNorm k (p.s j) (u i) ≤ p.M j)
    (hv : ∀ i, testNorm k (p.s j) (v i) ≤ p.B j)
    (h₀ : ∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ C) :
    let f := Positive.reading Q T V k (p.s j) (tolerance k) (p.B j) u
    Positive.Leg Q T V U k 1 (exp ((p.cap+2)*j)) (exp (-M*j)) u f ∧
      ∀ o, testNorm k (p.s j) (f o) ≤ 6*p.B j := by
  intro f
  obtain ⟨hx,hy⟩ := fare (q := b.late.bounds) h ht ha hs hp.passage.positive hp.self hu hv
  have hc o := (h₀ o).trans b.fit
  have he := (Positive.cut_fare hy hx).trans b.retained
  have hd := Positive.leg (q := b.late.bounds) hp.passage (Wedge.tolerance_pos k).le
    (Exchange.Cost.half k) hu hc he b.direct
  refine ⟨(hd.unit p.low_pos).mono (Set.Subset.refl _) b.price ?_,
    Positive.reading_bound hc k (p.s j) (tolerance k)⟩
  exact le_of_eq (by rw [← Real.exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
