module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retain the full precision of the weak replacement. This error
can be chosen independently of the fixed rate of comparison between
a child and its parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet
open Exchange.Projection (Bounds)
open Wedge (Matches tolerance)
open scoped Classical

variable {A I J O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    {S : Finset Site} {k : ℕ} {q : Bounds k} {δ : ℝ} {D : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J}
    {V : Kernel (↥S → A) I} {Y : Kernel (↥S → A) O}
    {u : I → Direction} {v : O → Direction}

local notation "P" => Q.predict T V k q.s δ u
local notation "R" => Q.predict T Y k q.s δ v

def loss (q : Bounds k) :=
  2*((k:ℝ)+1)*((((k:ℝ)+1)*q.η + q.τ*q.B) + q.τ*q.M + q.τ*(4*(3*q.M)))

theorem exterior
    (h : Exchange.Projection.Arm Q Y D k q.r q.s q.M q.B q.η q.E (report V u) v)
    (ht : T.Uses Dᶜ) (ha : Q.Accurate T Y (Expense.empty _) k q.s δ q.τ) :
    Matches Q T k q.s R (Exchange.source Q V u T) (((k:ℝ)+1)*q.η + q.τ*q.B) := by
  let d := fun i => Expense.fiber Q V T u i - Expense.fiber Q Y T v i
  have hx : ∑ i, testNorm k q.r (d i) ≤ ((k:ℝ)+1)*q.η := by
    refine Exchange.signed_sum d fun b hb => ?_
    have he := h.weak.test disjoint_compl_right (Located.guard ht b zero_le_one hb)
    rw [Expense.tested,Expense.tested,← sum_sub_distrib,mul_one] at he
    simp only [d,sub_mul]
    exact he
  have hd := (sum_le_sum fun i _ => Exchange.reduce q.small q.order k (d i)).trans hx
  intro a ha'
  refine (Refine.triangle _ _ (Exchange.source Q Y v T a) _).trans
    (add_le_add ?_ (Exchange.project ha q.height (h.small q.small q.order) a ha'))
  rw [Exchange.source,Exchange.source,Expense.tested,Expense.tested]
  exact (Expense.test_difference ha' zero_le_one hd).trans_eq (mul_one _)

theorem control
    (h : Exchange.Projection.Arm Q Y D k q.r q.s q.M q.B q.η q.E (report V u) v)
    (ht : T.Uses Dᶜ) (ha : Q.Accurate T Y (Expense.empty _) k q.s δ q.τ)
    (hs : Q.Faithful T k q.s (tolerance k) q.τ)
    (hv : Q.Accurate T V (Expense.empty _) k q.s δ q.τ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hp : ∀ o, 0 < Q.charge T o)
    (hm : ∀ i, testNorm k q.s (u i) ≤ q.M) :
    Q.fare T k q.s (P - R) ≤ loss q ∧ ∀ o, testNorm k q.s ((R) o) ≤ 3*q.B := by
  have hr (o) : testNorm k q.s ((R) o) ≤ 3*q.B :=
    Q.predict_bound _ _ hd hu _ (h.small q.small q.order) o (hp o)
  refine ⟨Exchange.distance (Exchange.project hv q.cost hm) (exterior (q := q) h ht ha)
    hs (mul_nonneg (by norm_num) q.cost) (fun o => Q.predict_bound _ _ hd hu u hm o (hp o)) ?_, hr⟩
  exact fun o => (hr o).trans (by linarith only [q.room,q.cost])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
