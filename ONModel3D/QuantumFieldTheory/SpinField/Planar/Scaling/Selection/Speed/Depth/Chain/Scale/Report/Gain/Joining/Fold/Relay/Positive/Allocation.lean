module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Short sections need only the individual forecast bounds. On the
long sections we compare a second pair of forecasts using exactly the
same direct readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet Reference
open Exchange.Projection (Bounds)
open Wedge (tolerance)
open scoped Classical

variable {A I J O W Ω : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    [Fintype W] [Fintype Ω] {S : Finset Site} {k : ℕ} {q : Bounds k}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {P : Kernel (↥S → A) W} {Y : Kernel (↥S → A) O}
    {V₀ : Set Site} {u : I → Direction} {v : W → Direction} {C₀ : Prop}

structure Trials (C₀ : Prop) (q : Bounds k) (Q : Model (↥S → A))
    (Y : Kernel (↥S → A) O) (V : Kernel (↥S → A) I) (P : Kernel (↥S → A) W)
    (D : Set Site) (u : I → Direction) (v : W → Direction) : Prop where
  left : ∀ i, testNorm k q.s (u i) ≤ q.M
  right : ∀ i, testNorm k q.s (v i) ≤ q.M
  separate : ∃ f g, Exchange.Projection.Arm Q Y D k q.r q.s q.M q.B q.η q.E (report V u) f ∧
    Exchange.Projection.Arm Q Y D k q.r q.s q.M q.B q.η q.E (report P v) g
  joint : C₀ → ∃ f g, Exchange.Projection.Pair Q Y D k q.r q.s q.M q.B q.η q.E
    (report V u) (report P v) f g ∧ Q.fare Y k q.s (f-g) ≤ 506*q.B^5*q.E

structure Allocation (C₀ : Prop) (q : Bounds k) (Q : Model Ω) (T : Kernel Ω J)
    (V : Kernel Ω I) (P : Kernel Ω W) (u : I → Direction) (v : W → Direction) : Prop where
  left : ∀ i, testNorm k q.s (u i) ≤ q.M
  right : ∀ i, testNorm k q.s (v i) ≤ q.M
  removed : Removed q Q T V (tolerance k) u
  removed' : Removed q Q T P (tolerance k) v
  fare : C₀ → Q.fare T k q.s
    (reading Q T V k q.s (tolerance k) q.B u - reading Q T P k q.s (tolerance k) q.B v) ≤
      (Exchange.Relay.fee k q.B+1)*q.E

set_option maxHeartbeats 1600000 in
theorem Trials.allocate (h : Trials C₀ q Q Y V P V₀ u v)
    (hs : Scope Q T Y V₀ k q.s (tolerance k) q.τ)
    (hv : Q.Accurate T V (Expense.empty _) k q.s (tolerance k) q.τ)
    (hp : Q.Accurate T P (Expense.empty _) k q.s (tolerance k) q.τ)
    (hh : 10*loss q ≤ q.E) :
    Allocation C₀ q Q T V P u v := by
  have hd := (Wedge.tolerance_pos k).le
  have hu := Exchange.Cost.half k
  obtain ⟨f,g,hf,hg⟩ := h.separate
  obtain ⟨ha,ha'⟩ := control (q := q) hf hs.exterior hs.accurate hs.faithful hv
    hd hu hs.positive h.left
  obtain ⟨hb,hb'⟩ := control (q := q) hg hs.exterior hs.accurate hs.faithful hp
    hd hu hs.positive h.right
  refine ⟨h.left,h.right,cut_fare ha' ha,cut_fare hb' hb,?_⟩
  intro hC
  obtain ⟨f',g',ht,he⟩ := h.joint hC
  have h₀ := Exchange.Relay.fare (q := q) hs.faithful hs.joint hs.accurate hd hu hs.positive
    (ht.fine.small q.small q.order) (ht.parent.small q.small q.order) he
  have h₁ := (compare (q := q) ht hs.exterior hs.accurate hs.faithful hv hp hd hu
    hs.positive h.left h.right h₀).2.2
  rw [add_mul,one_mul]
  exact h₁.trans (add_le_add le_rfl hh)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Finset Site} {h : S ⊆ Z} {s : ℕ} {n : ℤ}
    {U : ℤ → Expansion ℕ A X} {x : X}
    {T' : Kernel (↥Z → A) J} {V' : Kernel (↥Z → A) I} {P' : Kernel (↥Z → A) W}

theorem Allocation.extend (hb : Baseline U s n) (hc : Consistent U s n)
    (a : Allocation C₀ q (table hb S x) T V P u v)
    (ht : Pull h T T') (hv : Pull h V V') (hp : Pull h P P') :
    Allocation C₀ q (table hb Z x) T' V' P' u v := by
  refine ⟨a.left,a.right,ht.removed hb hc x hv a.removed,ht.removed hb hc x hp a.removed',?_⟩
  intro hC
  rw [ht.fare hb hc x,ht.direct hb hc x hv,ht.direct hb hc x hp]
  exact a.fare hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
