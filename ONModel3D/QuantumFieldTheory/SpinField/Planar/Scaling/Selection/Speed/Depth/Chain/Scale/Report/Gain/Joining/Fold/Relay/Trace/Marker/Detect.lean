module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the direct conditional reading to the one obtained from the inner magnetic ring. This uses the weak prediction only at exterior tests. -/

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

theorem detect
    (h : TreeJet.Pair Q k q.s D (report V u) (report Y v) q.M q.η)
    (ht : T.Uses Dᶜ) (ha : Q.Accurate T Y (Expense.empty _) k q.s (tolerance k) q.τ)
    (hv : ∀ i, testNorm k q.s (v i) ≤ q.B) :
    Matches Q T k q.s (Q.predict T Y k q.s (tolerance k) v) (Exchange.source Q V u T)
      (((k:ℝ)+1)*q.η + q.τ*q.B) := by
  intro a hb
  have he := h.test disjoint_compl_right (Located.guard ht a zero_le_one hb)
  rw [mul_one] at he
  refine (Refine.triangle _ _ (Exchange.source Q Y v T a) _).trans
    (add_le_add ?_ (Exchange.project ha q.height hv a hb))
  exact he.trans (le_mul_of_one_le_left h.nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem fare
    (h : TreeJet.Pair Q k q.s D (report V u) (report Y v) q.M q.η)
    (ht : T.Uses Dᶜ) (ha : Q.Accurate T Y (Expense.empty _) k q.s (tolerance k) q.τ)
    (hs : Q.Faithful T k q.s (tolerance k) q.τ)
    (hp : ∀ o, 0 < Q.charge T o)
    (h₀ : Q.Accurate T V (Expense.empty _) k q.s (tolerance k) q.τ)
    (hu : ∀ i, testNorm k q.s (u i) ≤ q.M)
    (hv : ∀ i, testNorm k q.s (v i) ≤ q.B) :
    Q.fare T k q.s (Q.predict T V k q.s (tolerance k) u -
      Q.predict T Y k q.s (tolerance k) v) ≤ Positive.loss q ∧
      ∀ o, testNorm k q.s (Q.predict T Y k q.s (tolerance k) v o) ≤ 3*q.B := by
  have hd := (Wedge.tolerance_pos k).le
  have he := Exchange.Cost.half k
  have hr (o) := Q.predict_bound T Y hd he v hv o (hp o)
  refine ⟨Exchange.distance (Exchange.project h₀ q.cost hu) (detect h ht ha hv)
    hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) q.cost)
    (fun o => Q.predict_bound _ _ hd he u hu o (hp o)) ?_,hr⟩
  exact fun o => (hr o).trans (by linarith only [q.room,q.cost])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
