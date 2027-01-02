module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the two direct, truncated predictions via a shared
auxiliary experiment. The cost of replacing each prediction by its
bounded counterpart is kept separate from the measured difference. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet
open Exchange.Projection (Bounds)
open Wedge (tolerance)
open scoped Classical

variable {A I J O W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O] [Fintype W]
    {S : Finset Site} {k : ℕ} {q : Bounds k} {δ E : ℝ} {D : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) W}
    {V : Kernel (↥S → A) I} {Y : Kernel (↥S → A) O}
    {u : I → Direction} {v : W → Direction} {f g : O → Direction}

def Removed {Ω H L : Type} [Fintype Ω] [Fintype H] [Fintype L]
    (q : Bounds k) (Q : Model Ω) (T : Kernel Ω H) (V : Kernel Ω L)
    (δ : ℝ) (u : L → Direction) :=
  Q.fare T k q.s (reading Q T V k q.s δ q.B u - Q.predict T V k q.s δ u) ≤ 4*loss q

local notation "a₀" => Q.predict T Y k q.s δ f
local notation "b₀" => Q.predict T Y k q.s δ g
local notation "a₁" => reading Q T V k q.s δ q.B u
local notation "b₁" => reading Q T P k q.s δ q.B v

theorem compare
    (h : Exchange.Projection.Pair Q Y D k q.r q.s q.M q.B q.η q.E
      (report V u) (report P v) f g)
    (ht : T.Uses Dᶜ) (ha : Q.Accurate T Y (Expense.empty _) k q.s δ q.τ)
    (hs : Q.Faithful T k q.s (tolerance k) q.τ)
    (hv : Q.Accurate T V (Expense.empty _) k q.s δ q.τ)
    (hp : Q.Accurate T P (Expense.empty _) k q.s δ q.τ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hz : ∀ o, 0 < Q.charge T o)
    (hm : ∀ i, testNorm k q.s (u i) ≤ q.M) (hm' : ∀ i, testNorm k q.s (v i) ≤ q.M)
    (he : Q.fare T k q.s (a₀-b₀) ≤ E) :
    Removed q Q T V δ u ∧ Removed q Q T P δ v ∧
    Q.fare T k q.s (a₁-b₁) ≤ E + 10*loss q := by
  obtain ⟨ha',hh⟩ := control (q := q) h.fine ht ha hs hv hd hu hz hm
  obtain ⟨hb',hh'⟩ := control (q := q) h.parent ht ha hs hp hd hu hz hm'
  refine ⟨cut_fare hh ha',cut_fare hh' hb',?_⟩
  have h₀ : Q.fare T k q.s (a₁-a₀) ≤ 5*loss q := cut_compare hh ha'
  have h₁ : Q.fare T k q.s (b₀-b₁) ≤ 5*loss q :=
    (symmetric ..).trans_le (cut_compare hh' hb')
  exact (triangle Q T k q.s _ a₀ _).trans ((add_le_add h₀
    ((triangle Q T k q.s _ b₀ _).trans (add_le_add he h₁))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
